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

Hexagon∙∙ : {a b c d e f : A}
    (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (s : a ≡ e) (t : e ≡ f) (u : f ≡ d) → Type _
Hexagon∙∙ p q r s t u = (p ∙∙ q ∙∙ r) ≡ (s ∙∙ t ∙∙ u)

{-# DISPLAY _≡_ (_∙∙_∙∙_ p q r) (_∙∙_∙∙_ s t u) = Hexagon∙∙ p q r s t u #-}

Hexagon∙ : {a b c d e f : A}
    (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (s : a ≡ e) (t : e ≡ f) (u : f ≡ d) → Type _
Hexagon∙ p q r s t u = p ∙ q ∙ r ≡ s ∙ t ∙ u

{-# DISPLAY _≡_ (_∙_ p (_∙_ q r)) (_∙_ s (_∙_ t u)) = Hexagon∙ p q r s t u #-}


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

Hexagon∙∙→Hexagon∙ :
    {a b c d e f : A}
    {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : a ≡ e} {t : e ≡ f} {u : f ≡ d}
    → Hexagon∙∙ p q r s t u → Hexagon∙ p q r s t u
Hexagon∙∙→Hexagon∙ {p = p} {q} {r} {s} {t} {u} P = sym (doubleCompPath≡compPath p q r) ∙ P ∙ doubleCompPath≡compPath s t u

Hexagon∙→Hexagon∙∙ :
    {a b c d e f : A}
    {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : a ≡ e} {t : e ≡ f} {u : f ≡ d}
    → Hexagon∙ p q r s t u → Hexagon∙∙ p q r s t u
Hexagon∙→Hexagon∙∙ {p = p} {q} {r} {s} {t} {u} P = doubleCompPath≡compPath p q r ∙ P ∙ sym (doubleCompPath≡compPath s t u)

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

Square→doubleCompPath : {a b c d : A} {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {x : a ≡ d}
    → Square q x (sym p) r → p ∙∙ q ∙∙ r ≡ x
Square→doubleCompPath {p = p} {q} {r} S i j =
    hcomp (λ k → λ { (j = i0) → p (~ k)
                   ; (j = i1) → r k
                   ; (i = i1) → S k j
                   })
          (q j)

Hexagon→Hexagon∙∙ :
    {a b c d e f : A}
    {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : a ≡ e} {t : e ≡ f} {u : f ≡ d}
    → Hexagon p q r s t u → Hexagon∙∙ p q r s t u
Hexagon→Hexagon∙∙ {p = p} {q} {r} {s} {t} {u} ⬡ =
    (p ∙∙ q ∙∙ r) ≡⟨ Square→doubleCompPath (flipSquare (⬡ .⬡₁)) ⟩
    ⬡ .⬡₌         ≡⟨ sym (Square→doubleCompPath (symP (flipSquare (⬡ .⬡₂)))) ⟩
    (s ∙∙ t ∙∙ u) ∎

Hexagon∙∙→Hexagon :
    {a b c d e f : A}
    {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : a ≡ e} {t : e ≡ f} {u : f ≡ d}
    → Hexagon∙∙ p q r s t u → Hexagon p q r s t u
Hexagon∙∙→Hexagon {p = p} {q} {r} {s} {t} {u} γ =
    hexagon (p ∙∙ q ∙∙ r)
      (flipSquare (doubleCompPath-filler p q r))
      (flipSquare (symP (doubleCompPath-filler s t u ▷ sym γ)))

Hexagon→Hexagon∙ :
    {a b c d e f : A}
    {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : a ≡ e} {t : e ≡ f} {u : f ≡ d}
    → Hexagon p q r s t u → Hexagon∙ p q r s t u
Hexagon→Hexagon∙ ⬡ = Hexagon∙∙→Hexagon∙ (Hexagon→Hexagon∙∙ ⬡)

Hexagon∙→Hexagon :
    {a b c d e f : A}
    {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : a ≡ e} {t : e ≡ f} {u : f ≡ d}
    → Hexagon∙ p q r s t u → Hexagon p q r s t u
Hexagon∙→Hexagon γ = Hexagon∙∙→Hexagon (Hexagon∙→Hexagon∙∙ γ)

Hexagon→compSquare :
    {a b c d e f : A}
    {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : a ≡ e} {t : e ≡ f} {u : f ≡ d}
    → Hexagon p q r s t u → Square (p ∙ q) (t ∙ u) s r
Hexagon→compSquare ⬡ = compPath→Square (sym (Hexagon→Hexagon∙ ⬡) ∙ assoc _ _ _)

Hexagon∙Square :
    {a b c d e f g h : A}
    {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : a ≡ e} {t : e ≡ f} {u : f ≡ d} {v : c ≡ g} {w : d ≡ h} {x : g ≡ h}
    → Hexagon p q r s t u → Square v w r x → Square (p ∙ q ∙ v) (t ∙ u ∙ w) s x
Hexagon∙Square {p = p} {q} {r} {s} {t} {u} {v} {w} {x} ⬡ □ i j =
  hcomp (λ k →
          λ { (i = i0) → (p ∙ compPath-filler q v k) j
            ; (i = i1) → (t ∙ compPath-filler u w k) j
            ; (j = i0) → s i
            ; (j = i1) → □ i k })
          (Hexagon→compSquare ⬡ i j)

Pentagon :
    {a b c d e : A}
    (p : a ≡ b) (q : b ≡ c) (r : a ≡ d) (s : d ≡ e) (t : e ≡ c) → Type _
Pentagon p q r s t = Hexagon p refl q r s t

Pentagon∙∙ : {a b c d e : A}
    (p : a ≡ b) (q : b ≡ c) (r : a ≡ d) (s : d ≡ e) (t : e ≡ c) → Type _
Pentagon∙∙ p q r s t = Hexagon∙∙ p refl q r s t

Pentagon∙ : {a b c d e : A}
    (p : a ≡ b) (q : b ≡ c) (r : a ≡ d) (s : d ≡ e) (t : e ≡ c) → Type _
Pentagon∙ p q r s t = Hexagon∙ p refl q r s t

{-# DISPLAY Hexagon p refl q r s t = Pentagon p q r s t #-}
{-# DISPLAY Hexagon∙∙ p refl q r s t = Pentagon∙∙ p q r s t #-}
{-# DISPLAY _≡_ (_∙∙_∙∙_ p refl q) (_∙∙_∙∙_ r s t) = Pentagon∙∙ p q r s t #-}
{-# DISPLAY Hexagon∙ p refl q r s t = Pentagon∙ p q r s t #-}
{-# DISPLAY _≡_ (_∙_ p (_∙_ refl q)) (_∙_ r (_∙_ s t)) = Pentagon∙ p q r s t #-}

Pentagon→Pentagon∙ :
    {a b c d e : A}
    {p : a ≡ b} {q : b ≡ c} {r : a ≡ d} {s : d ≡ e} {t : e ≡ c}
    → Pentagon p q r s t → Pentagon∙ p q r s t
Pentagon→Pentagon∙ = Hexagon→Hexagon∙

Pentagon∙→Pentagon :
    {a b c d e : A}
    {p : a ≡ b} {q : b ≡ c} {r : a ≡ d} {s : d ≡ e} {t : e ≡ c}
    → Pentagon∙ p q r s t → Pentagon p q r s t
Pentagon∙→Pentagon = Hexagon∙→Hexagon

Pentagon→compPath :
    {a b c d e : A}
    {p : a ≡ b} {q : b ≡ c} {r : a ≡ d} {s : d ≡ e} {t : e ≡ c}
    → Pentagon p q r s t → p ∙ q ≡ r ∙ s ∙ t
Pentagon→compPath {p = p} {q} ⬠ = ap (p ∙_) (lUnit q) ∙ Pentagon→Pentagon∙ ⬠

compPath→Pentagon :
    {a b c d e : A}
    {p : a ≡ b} {q : b ≡ c} {r : a ≡ d} {s : d ≡ e} {t : e ≡ c}
    → p ∙ q ≡ r ∙ s ∙ t → Pentagon p q r s t
compPath→Pentagon {p = p} {q} γ = Pentagon∙→Pentagon (ap (p ∙_) (sym (lUnit q)) ∙ γ)

HexagonFlip :
    {a b c d e f : A}
    {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : a ≡ e} {t : e ≡ f} {u : f ≡ d}
    → Hexagon p q r s t u → Hexagon s t u p q r
HexagonFlip ⬡ = Hexagon∙∙→Hexagon (sym (Hexagon→Hexagon∙∙ ⬡))

Hexagon∙∙001100 : {a b : A} (p : a ≡ b) → Hexagon∙∙ refl refl p p refl refl
Hexagon∙∙001100 p i j =
  hcomp (λ k →
          λ { (i = i0) → doubleCompPath-filler refl refl p k j
            ; (i = i1) → doubleCompPath-filler p refl refl k j
            ; (j = i0) → p (i ∧ ~ k)
            ; (j = i1) → p (i ∨ k) })
          (p i)
