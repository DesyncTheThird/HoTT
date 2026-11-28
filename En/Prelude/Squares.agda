module En.Prelude.Squares where

open import En.Prelude.Base public

private
  variable
    A B C D E F G H : Type ℓ

record Hexagon {ℓ} {A : Type ℓ}
    {a b c d e f : A}
    (p : a ≡ b) (q : b ≡ c) (r : c ≡ d)
    (s : a ≡ e) (t : e ≡ f) (u : f ≡ d)
    : Type ℓ where
    constructor hexagon
    field ⬡₌ : a ≡ d
    field ⬡₁ : Square (sym p) r q ⬡₌
    field ⬡₂ : Square s (sym u) ⬡₌ t

open Hexagon


-- b c d      c-->d
-- |   |  ->  b   f
-- a e f      a-->e

HexagonAssoc :
    {a b c d e f : A}
    {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : a ≡ e} {t : e ≡ f} {u : f ≡ d}
    → Square p u (s ∙ t) (q ∙ r) → Square (p ∙ q) (t ∙ u) s r
HexagonAssoc {p = p} {q} {r} {s} {t} {u} S = compPath→Square (assoc s t u ∙ Square→compPath S ∙ assoc p q r)
    -- hcomp (λ k → λ
    --   { (i = i0) → {!!}
    --   ; (i = i1) → {!!}
    --   ; (j = i0) → {!!}
    --   ; (j = i1) → {!!}
    --   }) (S i j)

HexagonAssoc⁻ :
    {a b c d e f : A}
    {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : a ≡ e} {t : e ≡ f} {u : f ≡ d}
    → Square (p ∙ q) (t ∙ u) s r → Square p u (s ∙ t) (q ∙ r)
HexagonAssoc⁻ {p = p} {q} {r} {s} {t} {u} S = compPath→Square ((sym (assoc s t u) ∙ Square→compPath S) ∙ sym (assoc p q r))


-- foo : {a b c d : A}
--     {p : a ≡ b} {q : c ≡ d} {r : a ≡ c} {s : b ≡ d}
--     →
--     (sym r ∙∙ p ∙∙ s) ≡ q → (r ∙ q ≡ p ∙ s)
-- foo {p = p} {q} {r} {s} P = ap (r ∙_) ((sym P) ∙ (doubleCompPath≡compPath (sym r) p s)) ∙ assoc r (sym r) (p ∙ s) ∙ ap (_∙ p ∙ s) (rCancel r) ∙ sym (lUnit (p ∙ s))

-- SquarePathIso :
--     {a b c d : A}
--     {p : a ≡ b} {q : c ≡ d} {r : a ≡ c} {s : b ≡ d}
--     → Iso (Square p q r s) (r ∙ q ≡ p ∙ s)
-- SquarePathIso {p = p} {q} {r} {s} = compIso (equivToIso (Square≃doubleComp p q r s)) (iso {!!} {!!} {!!} {!!})


-- HexagonAssocIso :
--     {a b c d e f : A}
--     {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : a ≡ e} {t : e ≡ f} {u : f ≡ d}
--     → Iso (Square p u (s ∙ t) (q ∙ r)) (Square (p ∙ q) (t ∙ u) s r)
-- HexagonAssocIso .Iso.fun = HexagonAssoc
-- HexagonAssocIso .Iso.inv = HexagonAssoc⁻
-- HexagonAssocIso .Iso.sec S = {!!}
-- HexagonAssocIso .Iso.ret S = {!!}

-- HexagonAssocEq :
--     {a b c d e f : A}
--     {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : a ≡ e} {t : e ≡ f} {u : f ≡ d}
--     → Square p u (s ∙ t) (q ∙ r) ≡ Square (p ∙ q) (t ∙ u) s r
-- HexagonAssocEq = isoToPath HexagonAssocIso

-- HexagonAssoc :
--     {a b c d e f : A}
--     {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : a ≡ e} {t : e ≡ f} {u : f ≡ d}
--     → Square p u (s ∙ t) (q ∙ r) ≡ Square (p ∙ q) (t ∙ u) s r
-- HexagonAssoc i = {!!}

invSides-fillerp :
    {a b c : A}
    (p : a ≡ b)
    (s : b ≡ a)
    (ps : p ≡ sym s)
    (q : c ≡ a)
    (r : a ≡ c)
    (qr : q ≡ sym r)
    → Square p q r s
invSides-fillerp {a = a} p s ps q r qr =
    tpt (λ x → Square p q r x) (ap sym ps)
        (tpt (λ y → Square p y r (sym p)) (sym qr)
            (invSides-filler p r))

--  e f        e f
-- a---d  ->  a \ d
--  b c        b c

HexagonRotate⁻ :
    {a b c d e f : A}
    {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : a ≡ e} {t : e ≡ f} {u : f ≡ d}
    (⬡ : Hexagon p q r s t u )
    → Hexagon (sym s) p q t u (sym r)
HexagonRotate⁻ {p = p} {q} {r} {s} {t} {u} ⬡ .⬡₌ = t ∙ u ∙ sym r
HexagonRotate⁻ {p = p} {q} {r} {s} {t} {u} ⬡ .⬡₁ i j = 
    hcomp (λ k → λ
      { (i = i0) → compPath→Square (sym (rUnit (sym p ∙ s))) j k
      ; (i = i1) → invSides-fillerp (sym q) q refl (u ∙ sym r) (r ∙ sym u) (sym (symDistr r (sym u))) j k
      ; (j = i0) → invSides-filler (sym p) q i k
      ; (j = i1) → compPath→Square (lUnit (t ∙ u ∙ sym r)) i k
      })
      ((⬡ .⬡₁ ∙h ⬡ .⬡₂ ) i j)
HexagonRotate⁻ {p = p} {q} {r} {s} {t} {u} ⬡ .⬡₂ = compPath→Square (sym (assoc t (u ∙ sym r) r) ∙ ap (t ∙_) (sym (assoc u (sym r) r)) ∙ ap (λ x → t ∙ u ∙ x) (lCancel r) ∙ ap (t ∙_) (sym (rUnit u)))

--  e f       e-->f
-- a---d  ->  a   d
--  b c       b-->c

Hexagon→Square :
    {a b c d e f : A}
    {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : a ≡ e} {t : e ≡ f} {u : f ≡ d}
    → Hexagon p q r s t u → Square (sym p ∙ s) (r ∙ sym u) q t
Hexagon→Square {p = p} {q} {r} {s} {t} {u} ⬡ = ⬡ .⬡₁ ∙h ⬡ .⬡₂

Square→Hexagon :
    {a b c d e f : A}
    {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : a ≡ e} {t : e ≡ f} {u : f ≡ d}
    → Square (sym p ∙ s) (r ∙ sym u) q t → Hexagon p q r s t u
Square→Hexagon {p = p} {q} {r} {s} {t} {u} S =
    hexagon (p ∙ q ∙ r)
            (compPath→Square ((lUnit _) ∙ ap (_∙ q ∙ r) (sym (lCancel p)) ∙ sym (assoc _ _ _) ))
            (compPath→Square ((sym (assoc p (q ∙ r) (sym u)) ∙ ap (p ∙_) (sym (assoc _ _ _) ∙ Square→compPath S)) ∙ assoc _ _ _ ∙ ap (_∙ t) (assoc _ _ _ ∙ ap (_∙ s) (rCancel p) ∙ sym (lUnit _))))

doubleCompPathEq→compPathEq :
    {a b c d e f : A}
    {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : a ≡ e} {t : e ≡ f} {u : f ≡ d}
    → (p ∙∙ q ∙∙ r) ≡ (s ∙∙ t ∙∙ u) → p ∙ q ∙ r ≡ s ∙ t ∙ u
doubleCompPathEq→compPathEq {p = p} {q} {r} {s} {t} {u} P = sym (doubleCompPath≡compPath p q r) ∙ P ∙ doubleCompPath≡compPath s t u

compPathEq→doubleCompPathEq :
    {a b c d e f : A}
    {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : a ≡ e} {t : e ≡ f} {u : f ≡ d}
    → p ∙ q ∙ r ≡ s ∙ t ∙ u → (p ∙∙ q ∙∙ r) ≡ (s ∙∙ t ∙∙ u)
compPathEq→doubleCompPathEq {p = p} {q} {r} {s} {t} {u} P = doubleCompPath≡compPath p q r ∙ P ∙ sym (doubleCompPath≡compPath s t u)

compPath→Square₁ : ∀ {ℓ} {A : Type ℓ} {a b c d : A} {p : a ≡ b} {q : c ≡ d} {r : a ≡ c} {s : b ≡ d}
    (γ : q ≡ sym r ∙ p ∙ s) → Square p q r s
compPath→Square₁ {p = p} {q} {r} {s} γ = compPath→Square
  (ap (r ∙_) γ ∙ assoc r (sym r) (p ∙ s) ∙ ap (_∙ (p ∙ s)) (rCancel r) ∙ sym (lUnit (p ∙ s)))

compPath→Square₂ : ∀ {ℓ} {A : Type ℓ} {a b c d : A} {p : a ≡ b} {q : c ≡ d} {r : a ≡ c} {s : b ≡ d}
    (γ : r ≡ p ∙ s ∙ sym q) → Square p q r s
compPath→Square₂ {p = p} {q} {r} {s} γ = compPath→Square
  (ap (_∙ q) γ ∙ sym (assoc p (s ∙ sym q) q)
  ∙ ap (p ∙_) (sym (assoc s (sym q) q) ∙ ap (s ∙_) (lCancel q) ∙ sym (rUnit s)))

compPath≡refl→≡sym : ∀ {ℓ} {A : Type ℓ} {a b : A} {p : a ≡ b} {q : b ≡ a}
    (γ : p ∙ q ≡ refl) → p ≡ sym q
compPath≡refl→≡sym {p = p} {q} γ =
  rUnit p ∙ ap (p ∙_) (sym (rCancel q)) ∙ assoc p q (sym q) ∙ ap (_∙ sym q) γ ∙ sym (lUnit (sym q))

compPath3→Square : {a b c d : A} {p : a ≡ d} {r : a ≡ b} {q : b ≡ c} {s : c ≡ d}
    → p ≡ r ∙ q ∙ s → Square r (sym s) p q
compPath3→Square {p = p} {r} {q} {s} γ =
    compPath→Square (ap (_∙ sym s) (γ ∙ assoc r q s) ∙ compPathr-cancel (sym s) (r ∙ q))

Square→compPath3 : {a b c d : A} {p : a ≡ d} {r : a ≡ b} {q : b ≡ c} {s : c ≡ d}
    → Square r (sym s) p q → p ≡ r ∙ q ∙ s
Square→compPath3 {p = p} {r} {q} {s} S =
    sym (compPathr-cancel s p) ∙ ap (_∙ s) (Square→compPath S) ∙ sym (assoc r q s)

compPath3→Square' : {a b c d : A} {x : a ≡ d} {p : a ≡ b} {q : b ≡ c} {r : c ≡ d}
    → x ≡ p ∙ q ∙ r → Square (sym p) r q x
compPath3→Square' {x = x} {p} {q} {r} γ =
    compPath→Square (sym (compPathl-cancel (sym p) (q ∙ r)) ∙ ap (sym p ∙_) (sym γ))

Square→compPath3' : {a b c d : A} {x : a ≡ d} {p : a ≡ b} {q : b ≡ c} {r : c ≡ d}
    → Square (sym p) r q x → x ≡ p ∙ q ∙ r
Square→compPath3' {x = x} {p} {q} {r} S =
    sym (compPathl-cancel p x) ∙ ap (p ∙_) (sym (Square→compPath S))

Hexagon→compPath :
    {a b c d e f : A}
    {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : a ≡ e} {t : e ≡ f} {u : f ≡ d}
    → Hexagon p q r s t u → p ∙ q ∙ r ≡ s ∙ t ∙ u
Hexagon→compPath ⬡ = sym (Square→compPath3' (⬡ .⬡₁)) ∙ Square→compPath3 (⬡ .⬡₂)

compPath→Hexagon :
    {a b c d e f : A}
    {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : a ≡ e} {t : e ≡ f} {u : f ≡ d}
    → p ∙ q ∙ r ≡ s ∙ t ∙ u → Hexagon p q r s t u
compPath→Hexagon {p = p} {q} {r} γ = hexagon (p ∙ q ∙ r) (compPath3→Square' refl) (compPath3→Square γ)

compPath→Hexagon∙∙ :
    {a b c d e f : A}
    {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : a ≡ e} {t : e ≡ f} {u : f ≡ d}
    → p ∙ q ∙ r ≡ s ∙ t ∙ u → Hexagon p q r s t u
compPath→Hexagon∙∙ {p = p} {q} {r} γ =
    hexagon (p ∙∙ q ∙∙ r)
      (flipSquare (doubleCompPath-filler p q r))
      (compPath3→Square (doubleCompPath≡compPath p q r ∙ γ))

Pentagon :
    {a b c d e : A}
    (p : a ≡ b) (q : b ≡ c) (r : a ≡ d) (s : d ≡ e) (t : e ≡ c) → Type _
Pentagon p q r s t = Hexagon p refl q r s t

Pentagon→compPath :
    {a b c d e : A}
    {p : a ≡ b} {q : b ≡ c} {r : a ≡ d} {s : d ≡ e} {t : e ≡ c}
    → Pentagon p q r s t → p ∙ q ≡ r ∙ s ∙ t
Pentagon→compPath {p = p} {q} ⬠ = ap (p ∙_) (lUnit q) ∙ Hexagon→compPath ⬠

compPath→Pentagon :
    {a b c d e : A}
    {p : a ≡ b} {q : b ≡ c} {r : a ≡ d} {s : d ≡ e} {t : e ≡ c}
    → p ∙ q ≡ r ∙ s ∙ t → Pentagon p q r s t
compPath→Pentagon {p = p} {q} γ = compPath→Hexagon (ap (p ∙_) (sym (lUnit q)) ∙ γ)

HexagonFlip :
    {a b c d e f : A}
    {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : a ≡ e} {t : e ≡ f} {u : f ≡ d}
    → Hexagon p q r s t u → Hexagon s t u p q r
HexagonFlip ⬡ = compPath→Hexagon (sym (Hexagon→compPath ⬡))

doubleCompPath→Hexagon :
    {a b c d e f : A}
    {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : a ≡ e} {t : e ≡ f} {u : f ≡ d}
    → (p ∙∙ q ∙∙ r) ≡ (s ∙∙ t ∙∙ u) → Hexagon p q r s t u
doubleCompPath→Hexagon P = compPath→Hexagon (doubleCompPathEq→compPathEq P)

Hexagon→doubleCompPath :
    {a b c d e f : A}
    {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : a ≡ e} {t : e ≡ f} {u : f ≡ d}
    → Hexagon p q r s t u → (p ∙∙ q ∙∙ r) ≡ (s ∙∙ t ∙∙ u)
Hexagon→doubleCompPath ⬡ = compPathEq→doubleCompPathEq (Hexagon→compPath ⬡)
