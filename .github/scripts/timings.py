#!/usr/bin/env python3

import argparse
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

MARKER = '<!-- agda-timings -->'
ROW = re.compile(r'^(\S+)\s+([\d,]+)ms\s*$')
SKIP = {'Total', 'Miscellaneous'}
REPO = Path(__file__).resolve().parents[2]
WORKTREE = 'worktree'


def git(*args, **kw):
    return subprocess.run(['git', '-C', str(REPO), *args], check=True, **kw)


def export(rev, dst):
    if rev == WORKTREE:
        files = git('ls-files', '-co', '--exclude-standard', '-z', capture_output=True).stdout
        tar = subprocess.run(['tar', '--null', '-T', '-', '-cf', '-'], cwd=REPO, input=files, capture_output=True, check=True)
        subprocess.run(['tar', '-xf', '-', '-C', dst], input=tar.stdout, check=True)
    else:
        archive = git('archive', rev, capture_output=True).stdout
        subprocess.run(['tar', '-xf', '-', '-C', dst], input=archive, check=True)


def label(rev):
    if rev == WORKTREE:
        return WORKTREE
    return git('rev-parse', '--short', rev, capture_output=True, text=True).stdout.strip()


def measure(rev, prover):
    with tempfile.TemporaryDirectory(prefix='agda-timings-') as tmp:
        export(rev, tmp)
        everything = subprocess.run([REPO / '.github/scripts/gen-everything.sh', f'--root={tmp}'], capture_output=True, text=True, check=True)
        (Path(tmp) / 'En/Everything.agda').write_text(everything.stdout)
        print(f'typechecking {label(rev)} in {tmp}', file=sys.stderr)
        start = time.monotonic()
        proc = subprocess.run([prover, '--profile=modules', '--build-library'], cwd=tmp, capture_output=True, text=True)
        wall = round((time.monotonic() - start) * 1000)
    modules = {}
    for line in proc.stdout.splitlines():
        if m := ROW.match(line):
            if m[1] not in SKIP:
                modules[m[1]] = int(m[2].replace(',', ''))
    if proc.returncode != 0:
        print(proc.stdout[-4000:], proc.stderr[-4000:], sep='\n', file=sys.stderr)
    return {'label': label(rev), 'ok': proc.returncode == 0, 'wall': wall, 'modules': modules}


def secs(ms):
    return f'{ms / 1000:.1f}s'


def delta(b, h, pct, ms):
    d = h - b
    p = d / b * 100 if b else 0
    noise = abs(d) < ms or abs(p) < pct
    mark = '⚪' if noise else ('🔴' if d > 0 else '🟢')
    return d, f'{mark} {d / 1000:+.1f}s ({p:+.0f}%)'


def table(header, rows):
    out = ['| ' + ' | '.join(header) + ' |', '|' + '---|' * len(header)]
    out += ['| ' + ' | '.join(r) + ' |' for r in rows]
    return '\n'.join(out)


def single(s):
    rows = sorted(s['modules'].items(), key=lambda kv: -kv[1])
    lines = [MARKER, f'### agda timings ({s["label"]})', '',
             f'total {secs(s["wall"])}' + ('' if s['ok'] else ' — **failed to typecheck**'), '',
             table(['module', 'time'], [(f'`{m}`', secs(t)) for m, t in rows])]
    return '\n'.join(lines)


def compare(b, h, pct, ms, top):
    bm, hm = b['modules'], h['modules']
    common = bm.keys() & hm.keys()
    changes = sorted(((m, *delta(bm[m], hm[m], pct, ms)) for m in common), key=lambda r: -abs(r[1]))
    flagged = [r for r in changes if not r[2].startswith('⚪')]
    worse = [r for r in flagged if r[1] > 0][:top]
    better = [r for r in flagged if r[1] < 0][:top]
    row = lambda r: (f'`{r[0]}`', secs(bm[r[0]]), secs(hm[r[0]]), r[2])
    hdr = ['module', 'base', 'head', 'Δ']

    lines = [MARKER, f'### agda timings: {b["label"]} → {h["label"]}', '']
    for s, name in ((b, 'base'), (h, 'head')):
        if not s['ok']:
            lines += [f'**{name} ({s["label"]}) failed to typecheck**, timings are partial', '']
    lines += [f'total {secs(b["wall"])} → {secs(h["wall"])}: {delta(b["wall"], h["wall"], pct, ms)[1]}', '',
              f'_changes under {pct}% or {secs(ms)} are treated as noise (⚪)_', '']
    if worse:
        lines += ['#### slower', '', table(hdr, map(row, worse)), '']
    if better:
        lines += ['#### faster', '', table(hdr, map(row, better)), '']
    if new := sorted(hm.keys() - bm.keys(), key=lambda m: -hm[m]):
        lines += ['#### new', '', table(['module', 'time'], [(f'`{m}`', secs(hm[m])) for m in new]), '']
    if gone := sorted(bm.keys() - hm.keys(), key=lambda m: -bm[m]):
        lines += ['#### removed', '', table(['module', 'time'], [(f'`{m}`', secs(bm[m])) for m in gone]), '']
    if not (worse or better or new or gone):
        lines += ['no significant per-module changes', '']
    lines += ['<details><summary>all modules</summary>', '', table(hdr, map(row, changes)), '', '</details>']
    return '\n'.join(lines)


def main():
    p = argparse.ArgumentParser(description='time a cold typecheck of the library per module, optionally comparing two revs')
    p.add_argument('base', nargs='?', default='main', help='base rev (default: main)')
    p.add_argument('head', nargs='?', help=f'head rev, or "{WORKTREE}" (default)')
    p.add_argument('--only', action='store_true', help='time a single rev (base) instead of comparing')
    p.add_argument('--prover', default='agda')
    p.add_argument('--out', type=Path, help='write markdown here instead of stdout')
    p.add_argument('--threshold-pct', type=float, default=10)
    p.add_argument('--threshold-ms', type=int, default=500)
    p.add_argument('--top', type=int, default=10)
    a = p.parse_args()

    if a.only:
        report = single(measure(a.base, a.prover))
    else:
        b = measure(a.base, a.prover)
        h = measure(a.head or WORKTREE, a.prover)
        report = compare(b, h, a.threshold_pct, a.threshold_ms, a.top)
    if a.out:
        a.out.write_text(report + '\n')
    else:
        print(report)


if __name__ == '__main__':
    main()
