module En.Prelude.Fillers where

open import En.Prelude.Shape public

private
  variable
    A : Type ℓ


module _ {a b : A} where

  -- b₁ ══════════ b₁
  -- ↑  ─────────  ↑
  -- p  ─────────  p
  -- │  ─────────  │
  -- a₀ ══════════ a₀
  --
  ⬭refl₀₁₁₀ : (p : a ≡ b) → Bigon₀₁₁₀ p p
  ⬭refl₀₁₁₀ p = refl

  -- a₀ ────p────→ b₁
  -- ║   │  │  │   ║
  -- ║   │  │  │   ║
  -- ║   │  │  │   ║
  -- a₀ ────p────→ b₁
  --
  ⬭refl₀₀₁₁ : (p : a ≡ b) → Bigon₀₀₁₁ p p
  ⬭refl₀₀₁₁ p i j = p i

  -- b₁ ══════════ b₁
  -- ↑  ───────┐   ║
  -- p  ────┐  │   ║
  -- │  ─┐  │  │   ║
  -- a₀ ────p────→ b₁
  --
  ⬭refl₀₁₁₁ : (p : a ≡ b) → Bigon₀₁₁₁ p p
  ⬭refl₀₁₁₁ p i j = p (i ∨ j)

  -- a₀ ────p────→ b₁
  -- ║   │  │  └─  ↑
  -- ║   │  └────  p
  -- ║   └───────  │
  -- a₀ ══════════ a₀
  --
  ⬭refl₀₀₁₀ : (p : a ≡ b) → Bigon₀₀₁₀ p p
  ⬭refl₀₀₁₀ p i j = p (i ∧ j)


module _ {a b c : A} where

  -- a₀ ──p──(b₁)──q──→ c₂
  -- ↑    │        │    ║
  -- p⁻¹  │   ┌────┘    ║
  -- │  ──┘   │         ║
  -- b₁ ──────q───────→ c₂
  --
  ∙-fill₀₁₂₂ : (p : a ≡ b) (q : b ≡ c) → Triangle₀₁₂₂ (sym p) (p ∙ q) q
  ∙-fill₀₁₂₂ p q = flipSquare (compPath-filler' p q)

  -- c₂ ═════════════ c₂
  -- ↑  ────────────  ↑
  -- q                p (b₁) q
  -- │       ┌──────  │
  -- │       │        │
  -- b₁ ────p⁻¹─────→ a₀
  --
  ∙-fill₀₂₂₁ : (p : a ≡ b) (q : b ≡ c) → Triangle₀₂₂₁ (sym p) (p ∙ q) q
  ∙-fill₀₂₂₁ = compPath-filler'

  sym-fill₀₁₀₂ : (p : a ≡ b) (q : a ≡ c) → Square p (sym q) q (sym p)
  sym-fill₀₁₀₂ p q i j =
    hcomp (λ k →
             λ { (i = i0) → p (j ∧ k)
               ; (i = i1) → q (~ j ∧ k)
               ; (j = i0) → q (i ∧ k)
               ; (j = i1) → p (~ i ∧ k) })
             a


module _ {a b c d : A} where

  -- d₃ ───────────r───────────→ c₂
  -- ↑             │             ↑
  -- │  ───────────┘             │
  -- p (b₁) q (c₂) r⁻¹           p (b₁) q
  -- │  ───────────────────────  │
  -- │                           │
  -- │  ───────────────────────  │
  -- a₀ ════════════════════════ a₀
  --
  ∙∙-fill₀₃₂₀ : (p : a ≡ b) (q : b ≡ c) (r : d ≡ c) → Square₀₃₂₀ p q r (p ∙∙ q ∙∙ sym r)
  ∙∙-fill₀₃₂₀ p q r k j =
    hcomp (λ l →
            λ { (j = i0) → p (~ l)
              ; (j = i1) → r (k ∨ ~ l)
              ; (k = i1) → compPath-filler' p q l j })
            (q j)

  -- d₃ ═════════════════════════ d₃
  -- ↑                            ↑
  -- │  ────────────────────────  │
  -- │                            │
  -- p (b₁) q (c₂) r⁻¹  ────────  q (c₂) r⁻¹
  -- │                            │
  -- │  ───────────┐              │
  -- │             │              │
  -- a₀ ───────────p────────────→ b₁
  --
  ∙∙-fill₀₃₃₁ : (p : a ≡ b) (q : b ≡ c) (r : d ≡ c) → Square₀₃₃₁ p q r (p ∙∙ q ∙∙ sym r)
  ∙∙-fill₀₃₃₁ p q r k j =
    hcomp (λ l →
            λ { (j = i0) → p (k ∨ ~ l)
              ; (j = i1) → r (~ l)
              ; (k = i1) → compPath-filler q (sym r) l j })
            (q j)
