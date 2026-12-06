module En.Prelude.Pasting where

open import En.Prelude.Hexagon public

private
  variable
    A : Type ℓ

module _ {a b c d : A} {p : a ≡ b} {q : b ≡ c} {r : d ≡ c} {s : a ≡ d} where

  -- f₅ ══════ b₁ ──q₁───→ c₂
  -- ↑         ↑           ↑
  -- p₀'  ⬭    p₀    □     r₂
  -- │         │           │
  -- e₄ ══════ a₀ ──s₃───→ d₃
  --
  _□∙₀⬭_ : {p' : a ≡ b} → Square p r s q → Bigon p p' → Square p' r s q
  S □∙₀⬭ B = □≡ B refl refl refl S

  -- b₁ ──q₁───→ c₂
  -- ↑           ↑
  -- p₀    □     r₂
  -- │           │
  -- a₀ ──s₃───→ d₃
  -- ║           ║
  -- ║     ⬭     ║
  -- ║           ║
  -- e₄ ──s₃'──→ f₅
  --
  _□∙₃⬭_ : {s' : a ≡ d} → Square p r s q → Bigon s s' → Square p r s' q
  S □∙₃⬭ B = □≡ refl refl refl B S

private
  Square→doubleCompPath : {a b c d : A} {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {x : a ≡ d}
    → Square q x (sym p) r → p ∙∙ q ∙∙ r ≡ x
  Square→doubleCompPath {p = p} {q} {r} S i j =
    hcomp (λ k →
            λ { (j = i0) → p (~ k)
              ; (j = i1) → r k
              ; (i = i1) → S k j })
            (q j)

--      b₁ ──q₁──→ c₂
--     ^             \
--    p₀     ⬡₁       r₂
--   /                 v
-- a₀ ───────⬡₌───────→ d₃
--   \                 ^
--    u₅     ⬡₂       s₃
--     v             /
--      f₅ ──t₄──→ e₄
-- (3,3) cell
--
record Hexagon {A : Type ℓ} {a b c d e f : A}
    (p : a ≡ b) (q : b ≡ c) (r : c ≡ d)
    (s : e ≡ d) (t : f ≡ e) (u : a ≡ f)
    : Type ℓ where
  constructor hexagon
  field ⬡₌ : a ≡ d
  field ⬡₁ : Square (sym p) r q ⬡₌
  field ⬡₂ : Square u (sym s) ⬡₌ t

open Hexagon

module _ {a b c d e f : A}
  {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : e ≡ d} {t : f ≡ e} {u : a ≡ f} where
  opaque

    ⬡→⬡∙∙ : Hexagon p q r s t u → Hexagon∙∙ p q r s t u
    ⬡→⬡∙∙ H =
      (p ∙∙ q ∙∙ r)
        ≡⟨ Square→doubleCompPath (flipSquare (H .⬡₁)) ⟩
      H .⬡₌
        ≡⟨ sym (Square→doubleCompPath (symP (flipSquare (H .⬡₂)))) ⟩
      (u ∙∙ t ∙∙ s)
        ∎

    ⬡∙∙→⬡ : Hexagon∙∙ p q r s t u → Hexagon p q r s t u
    ⬡∙∙→⬡ H .⬡₌ = p ∙∙ q ∙∙ r
    ⬡∙∙→⬡ H .⬡₁ = flipSquare (doubleCompPath-filler p q r)
    ⬡∙∙→⬡ H .⬡₂ = flipSquare (symP (doubleCompPath-filler u t s ▷ sym H))

    ⬡→⬡₁₅₄₂ : Hexagon p q r s t u → Hexagon₁₅₄₂ p q r s t u
    ⬡→⬡₁₅₄₂ H = H .⬡₁ ∙h H .⬡₂

    ⬡→⬡₁₂₄₅ : Hexagon p q r s t u → Hexagon₁₂₄₅ p q r s t u
    ⬡→⬡₁₂₄₅ H = flipSquare (⬡→⬡₁₅₄₂ H)

    ⬡→⬡∙ : Hexagon p q r s t u → Hexagon∙ p q r s t u
    ⬡→⬡∙ = ⬡∙∙→⬡∙ ∘ ⬡→⬡∙∙

    ⬡∙→⬡ : Hexagon∙ p q r s t u → Hexagon p q r s t u
    ⬡∙→⬡ = ⬡∙∙→⬡ ∘ ⬡∙→⬡∙∙
