#!/usr/bin/env python3

import argparse
import functools
import json
import os
import platform
import re
import shutil
import statistics as st
import subprocess
import sys
import tempfile
import time
from pathlib import Path

MARKER = '<!-- agda-timings -->'
ROW = re.compile(r'^(\S+)\s+([\d,]+)ms\s*$')
CHECKING = re.compile(r'^\s*Checking (\S+) \((.*)\)\.\s*$')
WORKTREE = 'worktree'
TOP = 'top level'
NONE = '·'
DEFAULTS = {'floor_ms': 50, 'floor_pct': 1, 'spread_factor': 1.5, 'threshold_pct': 10, 'top': 10, 'marker': MARKER}


def log(*args, **kw):
    print(*args, **kw, file=sys.stderr, flush=True)


@functools.cache
def toplevel():
    return Path(subprocess.run(['git', 'rev-parse', '--show-toplevel'], capture_output=True, text=True, check=True).stdout.strip())


# run from the git root
def git(*args, **kw):
    return subprocess.run(['git', '-C', str(toplevel()), *args], check=True, **kw)


def export(rev, dst):
    if rev == WORKTREE:
        files = git('ls-files', '-co', '--exclude-standard', '-z', capture_output=True).stdout
        tar = subprocess.run(['tar', '--null', '-T', '-', '-cf', '-'], cwd=toplevel(), input=files, capture_output=True, check=True)
        subprocess.run(['tar', '-xf', '-', '-C', dst], input=tar.stdout, check=True)
    else:
        archive = git('archive', rev, capture_output=True).stdout
        subprocess.run(['tar', '-xf', '-', '-C', dst], input=archive, check=True)


def label(rev):
    if rev == WORKTREE:
        return WORKTREE
    return git('rev-parse', '--short', rev, capture_output=True, text=True).stdout.strip()


def cpu():
    model = ''
    try:
        if sys.platform == 'darwin':
            model = subprocess.run(['sysctl', '-n', 'machdep.cpu.brand_string'], capture_output=True, text=True).stdout.strip()
        elif Path('/proc/cpuinfo').exists():
            model = next((l.split(':', 1)[1].strip() for l in Path('/proc/cpuinfo').read_text().splitlines() if l.startswith('model name')), '')
    except OSError:
        pass
    return f'{model or platform.processor() or platform.machine()} · {os.cpu_count()} cores'


# linux only
def isolate():
    prefix, done = [], []
    if not sys.platform.startswith('linux'):
        return prefix, 'none applied'
    try:
        cpus = sorted(os.sched_getaffinity(0))
        pick = cpus[-1] if len(cpus) > 1 else cpus[0]
        os.sched_setaffinity(0, {pick})
        done.append(f'affinity cpu {pick}')
    except (AttributeError, OSError):
        done.append('affinity unchanged')
    arch = ['setarch', platform.machine(), '-R']
    try:
        ok = subprocess.run([*arch, 'true'], capture_output=True).returncode == 0
    except OSError:
        ok = False
    if ok:
        prefix = arch
    done.append('no aslr' if ok else 'aslr unchanged')
    nice = -10
    try:
        os.setpriority(os.PRIO_PROCESS, 0, nice)
        done.append(f'priority {nice}')
    except (AttributeError, OSError):
        try:
            ok = subprocess.run(['sudo', '-n', 'renice', '-n', str(nice), '-p', str(os.getpid())], capture_output=True).returncode == 0
        except OSError:
            ok = False
        done.append(f'priority {nice} (sudo)' if ok else 'priority unchanged')
    return prefix, ' · '.join(done)


def build(tree, prover, prefix=()):
    shutil.rmtree(tree / '_build', ignore_errors=True)
    if stale := next(tree.rglob('*.agdai'), None):
        sys.exit(f'error: interface {stale} survived, build would not be cold')
    start = time.monotonic()
    proc = subprocess.run([*prefix, prover, '--profile=modules', '--build-library'], cwd=tree, capture_output=True, text=True)
    wall = round((time.monotonic() - start) * 1000)
    root = str(tree.resolve()) + '/'
    b = {'ok': proc.returncode == 0, 'wall': wall, 'total': None, 'misc': None, 'modules': {}}
    for line in proc.stdout.splitlines():
        if m := ROW.match(line):
            ms = int(m[2].replace(',', ''))
            if m[1] == 'Total':
                b['total'] = ms
            elif m[1] == 'Miscellaneous':
                b['misc'] = ms
            else:
                b['modules'][m[1]] = ms
        elif (m := CHECKING.match(line)) and str(Path(m[2]).resolve()).startswith(root):
            b['modules'].setdefault(m[1], 0)
    if not b['ok']:
        log(proc.stdout[-4000:], proc.stderr[-4000:], sep='\n')
    return b


# statistics

def stats(xs):
    xs = [x for x in xs if x is not None]
    if not xs:
        return None
    many = len(xs) > 1
    return {'min': min(xs), 'mean': st.mean(xs), 'n': len(xs),
            'sd': st.stdev(xs) if many else None, 'range': max(xs) - min(xs) if many else None}


def groups(names):
    parent = lambda n: n.rpartition('.')[0]
    # common namespace prefix
    nested = [n.split('.')[:-1] for n in names if '.' in n]
    root = []
    for parts in zip(*nested):
        if len(set(parts)) > 1:
            break
        root.append(parts[0])
    root = '.'.join(root)
    parents = {parent(n) for n in names}
    def key(n):
        if parent(n) not in (root, ''):
            return parent(n)
        return n if n in parents else TOP
    return key


def verdict(b, h, cfg):
    d = h['min'] - b['min']
    p = d / b['min'] * 100 if b['min'] else 0
    floor = max(cfg['floor_ms'], cfg['floor_pct'] / 100 * b['min'])
    if b['range'] is not None and h['range'] is not None:
        rng = max(b['range'], h['range'])
        mark = '⚪' if abs(d) <= floor or abs(d) <= rng else '🟡' if abs(d) <= rng * cfg['spread_factor'] else None
    else:
        mark = None if abs(d) >= floor and abs(p) >= cfg['threshold_pct'] else '⚪'
    mark = mark or ('🔴' if d > 0 else '🟢')
    return d, mark, f'{mark} {d:+,} ({p:+.0f}%)'


# rendering

def n(x):
    return f'{round(x):,}'


def cell(s):
    if s is None:
        return NONE
    return n(s['min']) + (f' ±{n(s["sd"])}' if s['sd'] is not None else '')


def table(header, rows):
    out = ['| ' + ' | '.join(header) + ' |', '|' + '---|' * len(header)]
    out += ['| ' + ' | '.join(r) + ' |' for r in rows]
    return '\n'.join(out)


def collect(data, sides):
    rounds = data['rounds']
    names = sorted({m for r in rounds for k in sides for m in r[k]['modules']})
    key = groups(names)
    gs = sorted({key(m) for m in names})
    def side(k):
        bs = [r[k] for r in rounds]
        mods = {m: stats([b['modules'].get(m) for b in bs]) for m in names}
        grp = {g: stats([sum(v for m, v in b['modules'].items() if key(m) == g)
                         if any(key(m) == g for m in b['modules']) else None for b in bs]) for g in gs}
        return {'ok': all(b['ok'] for b in bs), 'wall': [b['wall'] for b in bs],
                'total': stats([b['total'] for b in bs]), 'misc': stats([b['misc'] for b in bs]),
                'modules': {m: s for m, s in mods.items() if s}, 'groups': {g: s for g, s in grp.items() if s}}
    return {k: side(k) for k in sides}, key


def status(data, who, compare):
    done, planned = len(data['rounds']), data['settings']['rounds']
    if done == 0:
        step = 'warming up' if data['settings']['warmup'] else 'round 1 running'
        return [f'🟠 started for `{who}`: {step}, {planned} rounds planned', '']
    if done < planned:
        return [f'🟠 round {done} of {planned} done, round {done + 1} running (`{who}`): **provisional**', '']
    if done == 1 and compare:
        return ['_single round: **provisional**_', '']
    return []


def relsd(S, sides, cfg):
    rel = [s['sd'] / s['mean'] * 100 for k in sides for s in S[k]['modules'].values()
           if s['sd'] is not None and s['min'] >= cfg['floor_ms']]
    return st.median(rel) if rel else None


def context(data, S, sides, cfg):
    rounds = len(data['rounds'])
    med = relsd(S, sides, cfg)
    return f'<sub>{rounds} round{"s" if rounds > 1 else ""}' + (f' · noise ±{med:.1f}%' if med is not None else '') + '</sub>'


def stats_line(data, S, sides):
    sd = ' / '.join(f'±{n(S[k]["total"]["sd"])}' if S[k]['total'] and S[k]['total']['sd'] is not None else NONE for k in sides)
    order = ', '.join(' '.join(k[0].upper() for k in r['order']) for r in data['rounds'])
    warm = 'yes' if data['settings']['warmup'] else 'no'
    host = data.get('host', {})
    return (f'total sd {sd} ms ({"/".join(sides)}) · order {order} · warm-up {warm}\n\n'
            f'cpu {host.get("cpu", NONE)} · isolation {host.get("isolation", NONE)}')


def walls(S, sides):
    return ' · '.join(f'{k} ' + ' / '.join(n(w) for w in S[k]['wall']) for k in sides)


def render(data, cfg):
    sides = [k for k in ('base', 'head') if data.get(k)]
    lab = {k: data[k]['label'] for k in sides}
    who = lab[sides[-1]]
    name = Path(data['settings'].get('prover', 'agda')).name
    title = f'### {name} timings: {lab["base"]} → {lab["head"]}' if len(sides) == 2 else f'### {name} timings ({who})'
    lines = [cfg['marker'], title, '', *status(data, who, len(sides) == 2)]
    if not data['rounds']:
        return '\n'.join(lines)
    S, key = collect(data, sides)
    for k in sides:
        if not S[k]['ok']:
            lines += [f'🟣 **{k} ({lab[k]}) failed to typecheck**, timings are partial', '']
    rounds = len(data['rounds'])
    over = f'min ±sd over {rounds} cold builds' if rounds > 1 else 'one cold build'
    cpu = f'CPU time from Agda\'s profile, {over} per side; wall-clock per build: {walls(S, sides)} ms'
    count = lambda s, g: sum(key(m) == g for m in s['modules'])
    if len(sides) == 1:
        s = S['base']
        rows = sorted(s['modules'].items(), key=lambda kv: -kv[1]['min'])
        lines += [f'**total {cell(s["total"])} ms**', '', context(data, S, sides, cfg), '',
                  '<details><summary>details</summary>', '',
                  f'miscellaneous {cell(s["misc"])} ms', '', cpu, '', stats_line(data, S, sides), '',
                  table(['group', 'modules', 'ms'], [(f'`{g}`', str(count(s, g)), cell(v))
                                                    for g, v in sorted(s['groups'].items(), key=lambda kv: -kv[1]['min'])]), '',
                  table(['module', 'min ±sd', 'mean', 'range'],
                        [(f'`{m}`', cell(v), n(v['mean']), NONE if v['range'] is None else n(v['range'])) for m, v in rows]),
                  '', '</details>']
        return '\n'.join(lines)

    B, H = S['base'], S['head']
    if B['total'] and H['total']:
        lines += [f'**total {cell(B["total"])} → {cell(H["total"])} ms**: {verdict(B["total"], H["total"], cfg)[2]}', '']

    common = B['modules'].keys() & H['modules'].keys()
    changes = sorted(((m, *verdict(B['modules'][m], H['modules'][m], cfg)) for m in common), key=lambda r: (-abs(r[1]), r[0]))
    worse = [r for r in changes if r[2] == '🔴'][:cfg['top']]
    better = [r for r in changes if r[2] == '🟢'][:cfg['top']]
    border = [r for r in changes if r[2] == '🟡'][:cfg['top']]
    row = lambda r: (f'`{r[0]}`', cell(B['modules'][r[0]]), cell(H['modules'][r[0]]), r[3])
    hdr = ['module', 'base ms', 'head ms', 'Δ ms']
    new = sorted(H['modules'].keys() - B['modules'].keys(), key=lambda m: -H['modules'][m]['min'])
    gone = sorted(B['modules'].keys() - H['modules'].keys(), key=lambda m: -B['modules'][m]['min'])
    for title, rs in (('slower', worse), ('faster', better), ('borderline', border)):
        if rs:
            lines += [f'#### {title}', '', table(hdr, map(row, rs)), '']
    if new:
        lines += ['#### new', '', table(['module', 'ms'], [(f'🔵 `{m}`', cell(H['modules'][m])) for m in new]), '']
    if gone:
        lines += ['#### removed', '', table(['module', 'ms'], [(f'⚫ `{m}`', cell(B['modules'][m])) for m in gone]), '']
    if not (worse or better or border or new or gone):
        lines += ['no significant changes', '']

    big = lambda g: -max(s['min'] for s in (B['groups'].get(g), H['groups'].get(g)) if s)
    grows = []
    for g in sorted(B['groups'].keys() | H['groups'].keys(), key=lambda g: (big(g), g)):
        b, h = B['groups'].get(g), H['groups'].get(g)
        mark, d = (verdict(b, h, cfg)[1:]) if b and h else (('🔵', '🔵 new') if h else ('⚫', '⚫ removed'))
        cnt = str(count(B, g)) + (f'→{count(H, g)}' if count(H, g) != count(B, g) else '')
        grows.append((mark, (f'`{g}`', cnt, cell(b), cell(h), d)))
    ghdr = ['group', 'modules', 'base ms', 'head ms', 'Δ ms']
    if marked := [r for mark, r in grows if mark != '⚪']:
        lines += ['#### groups', '', table(ghdr, marked), '']
    lines += [context(data, S, sides, cfg), '']

    if rounds > 1:
        rule = (f'_⚪ |Δ| ≤ max({cfg["floor_ms"]}ms, {cfg["floor_pct"]:g}%) or ≤ range; 🟡 ≤ range × {cfg["spread_factor"]:g}; '
                f'🔴🟢 beyond; Δ of minima, range the largest max − min of either side_')
    else:
        rule = f'_⚪ |Δ| under max({cfg["floor_ms"]}ms, {cfg["floor_pct"]:g}%) or {cfg["threshold_pct"]:g}%_'
    legend = ['🔴 slower', '🟢 faster', *(['🟡 borderline'] if rounds > 1 else []), '⚪ noise', '🔵 new', '⚫ removed', '🟣 failed', '🟠 running']
    misc = f'miscellaneous {cell(B["misc"])} → {cell(H["misc"])} ms: {verdict(B["misc"], H["misc"], cfg)[2]}' if B['misc'] and H['misc'] else ''
    rng = lambda s: NONE if s is None or s['range'] is None else n(s['range'])
    mean = lambda s: NONE if s is None else n(s['mean'])
    full = [(f'`{m}`', cell(B['modules'][m]), cell(H['modules'][m]), d, f'{mean(B["modules"][m])} / {mean(H["modules"][m])}',
             f'{rng(B["modules"][m])} / {rng(H["modules"][m])}') for m, _, _, d in changes]
    full += [(f'`{m}`', NONE, cell(H['modules'][m]), '🔵 new', f'{NONE} / {mean(H["modules"][m])}', f'{NONE} / {rng(H["modules"][m])}') for m in new]
    full += [(f'`{m}`', cell(B['modules'][m]), NONE, '⚫ removed', f'{mean(B["modules"][m])} / {NONE}', f'{rng(B["modules"][m])} / {NONE}') for m in gone]
    lines += ['<details><summary>details</summary>', '', ' · '.join(legend), '', rule, '',
              *([misc, ''] if misc else []), cpu, '', stats_line(data, S, sides), '',
              table(ghdr, [r for _, r in grows]), '',
              table(['module', 'base min ±sd', 'head min ±sd', 'Δ min', 'mean b / h', 'range b / h'], full), '', '</details>']
    return '\n'.join(lines)


# driver

def gh(*args, body=None):
    return subprocess.run(['gh', *args], input=body, capture_output=True, text=True, check=True, timeout=120).stdout


def repo(a):
    if not a.repo:
        a.repo = os.environ.get('GITHUB_REPOSITORY') or gh('repo', 'view', '--json', 'nameWithOwner', '-q', '.nameWithOwner').strip()
    return a.repo


def upsert(a, marker, body, stage):
    if a.dry_run:
        print(f'dry run: would upsert the comment marked {marker} on {a.repo or os.environ.get("GITHUB_REPOSITORY") or "(gh repo view)"}#{a.pr} ({stage}):',
              body, sep='\n', file=sys.stderr)
        return
    r = repo(a)
    ids = gh('api', '--paginate', f'repos/{r}/issues/{a.pr}/comments', '-q', f'.[] | select(.body | startswith({json.dumps(marker)})) | .id').split()
    if ids:
        gh('api', '-X', 'PATCH', f'repos/{r}/issues/comments/{ids[0]}', '-F', 'body=@-', body=body)
    else:
        gh('api', f'repos/{r}/issues/{a.pr}/comments', '-F', 'body=@-', body=body)


def publish(a, cfg, report, stage):
    body = report + (f'\n{a.footer}\n' if a.footer else '')
    try:
        if a.pr:
            upsert(a, cfg['marker'], body, stage)
        if a.summary and stage == 'final':
            if a.dry_run:
                print(f'dry run: would append to {a.summary}', file=sys.stderr)
            else:
                with open(a.summary, 'a') as f:
                    f.write(body)
    except (OSError, subprocess.SubprocessError) as e:
        log(f'publish ({stage}) failed: {e}', getattr(e, 'stderr', '') or '')


def emit(a, data, cfg, stage):
    if a.json and not a.replay:
        a.json.write_text(json.dumps(data, indent=1) + '\n')
    report = render(data, cfg) + '\n'
    if a.out:
        a.out.write_text(report)
    elif stage == 'final' or a.replay:
        sys.stdout.write(report)
    publish(a, cfg, report, stage)


def run(a, cfg):
    revs = {'base': a.base} if a.only else {'base': a.base, 'head': a.head or WORKTREE}
    data = {'version': 1, 'settings': {'rounds': a.rounds, 'warmup': not a.no_warmup, 'prover': a.prover, **cfg},
            'warmup': None, 'rounds': [], 'host': {'cpu': cpu(), 'isolation': 'off'}}
    for k, rev in revs.items():
        data[k] = {'rev': rev, 'label': label(rev)}
    with tempfile.TemporaryDirectory(prefix='agda-timings-') as tmp:
        trees = {k: Path(tmp) / k for k in revs}
        for k, rev in revs.items():
            trees[k].mkdir()
            export(rev, trees[k])
        log(f'trees in {tmp}')
        prefix = []
        if a.isolate:
            prefix, data['host']['isolation'] = isolate()
            log(f'isolation: {data["host"]["isolation"]}')
        emit(a, data, cfg, 'start')
        if not a.no_warmup:
            log('warm-up: base (discarded)')
            data['warmup'] = {'wall': build(trees['base'], a.prover, prefix)['wall']}
        for i in range(a.rounds):
            order = list(revs)[::1 if i % 2 == 0 else -1]
            r = {'order': order}
            for k in order:
                r[k] = b = build(trees[k], a.prover, prefix)
                log(f'round {i + 1}/{a.rounds} {k} {data[k]["label"]}: total {n(b["total"] or 0)}ms cpu, {n(b["wall"])}ms wall'
                    + ('' if b['ok'] else ', FAILED'))
            data['rounds'].append(r)
            emit(a, data, cfg, 'final' if i == a.rounds - 1 else 'round')


def main():
    p = argparse.ArgumentParser(description='time cold agda builds per module')
    p.add_argument('base', nargs='?', default='main', help='base rev (default: main)')
    p.add_argument('head', nargs='?', help=f'head rev (default: {WORKTREE})')
    p.add_argument('--only', action='store_true', help='time base only')
    p.add_argument('--prover', default='agda', help='prover (default: agda)')
    p.add_argument('--rounds', type=int, help='rounds (default: 3), or rounds to replay')
    p.add_argument('--no-warmup', action='store_true', help='skip the warm-up build')
    p.add_argument('--isolate', action='store_true', help='pin, no aslr, raise priority (linux)')
    p.add_argument('--floor-ms', type=int, help=f'noise floor (default: {DEFAULTS["floor_ms"]})')
    p.add_argument('--floor-pct', type=float, help=f'relative noise floor (default: {DEFAULTS["floor_pct"]:g})')
    p.add_argument('--spread-factor', type=float, help=f'noise as range multiple (default: {DEFAULTS["spread_factor"]:g})')
    p.add_argument('--threshold-pct', type=float, help=f'one-round noise %% (default: {DEFAULTS["threshold_pct"]:g})')
    p.add_argument('--top', type=int, help=f'rows per table (default: {DEFAULTS["top"]})')
    p.add_argument('--out', type=Path, help='report file (default: stdout)')
    p.add_argument('--pr', type=int, metavar='NUMBER', help='pr to comment on')
    p.add_argument('--repo', metavar='OWNER/NAME', help='repo (default: $GITHUB_REPOSITORY)')
    p.add_argument('--marker', help=f'comment marker (default: {MARKER})')
    p.add_argument('--footer', metavar='TEXT', help='footer line')
    p.add_argument('--summary', type=Path, metavar='PATH', help='file to append the final report to')
    p.add_argument('--dry-run', action='store_true', help='print instead of publishing')
    p.add_argument('--json', type=Path, help='samples file')
    p.add_argument('--replay', type=Path, help='render a samples file')
    a = p.parse_args()

    saved = {}
    if a.replay:
        data = json.loads(a.replay.read_text())
        if a.rounds is not None:
            data['rounds'] = data['rounds'][:a.rounds]
        saved = data['settings']
    cfg = {k: v if (v := getattr(a, k)) is not None else saved.get(k, d) for k, d in DEFAULTS.items()}
    if a.replay:
        done, planned = len(data['rounds']), data['settings']['rounds']
        emit(a, data, cfg, 'start' if not done else 'final' if done >= planned else 'round')
        return
    if a.rounds is None:
        a.rounds = 3
    if a.rounds < 1:
        p.error('--rounds must be at least 1')
    run(a, cfg)


if __name__ == '__main__':
    main()
