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
  ∙-fill₀₁₂₂ p q i j =
    hcomp (λ k →
             λ { (i = i0) → p (~ j)
               ; (i = i1) → q k
               ; (j = i0) → q (i ∧ k) })
             (p (i ∨ ~ j))

  -- c₂ ═════════════ c₂
  -- ↑  ────────────  ↑
  -- q                p (b₁) q
  -- │       ┌──────  │
  -- │       │        │
  -- b₁ ────p⁻¹─────→ a₀
  --
  ∙-fill₀₂₂₁ : (p : a ≡ b) (q : b ≡ c) → Triangle₀₂₂₁ (sym p) (p ∙ q) q
  ∙-fill₀₂₂₁ = compPath-filler'

  -- a₀ ──p──(b₁)──q──→ c₂
  -- ║    │        │    ↑
  -- ║    └───┐    └──  q
  -- ║        │         │
  -- a₀ ──────p───────→ b₁
  --
  ∙-fill₀₀₂₁ : (p : a ≡ b) (q : b ≡ c) → Triangle₀₀₂₁ p q (p ∙ q)
  ∙-fill₀₀₂₁ p q i j =
    hcomp (λ k →
             λ { (i = i0) → a
               ; (i = i1) → q (j ∧ k)
               ; (j = i0) → p i })
             (p i)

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

  -- a₀ ───────p──(b₁)──q────────→ c₂
  -- ║         │        │          ↑
  -- ║    ┌────┘   ┌────┘    ┌───  r
  -- ║    │        │         │     │
  -- a₀ ──p──(b₁)──q──(c₂)──r⁻¹──→ d₃
  --
  ∙∙-fill₀₀₂₃ : (p : a ≡ b) (q : b ≡ c) (r : d ≡ c) → Square₀₀₂₃ p q r (p ∙∙ q ∙∙ sym r)
  ∙∙-fill₀₀₂₃ p q r i j =
    hcomp (λ l →
            λ { (i = i0) → p (~ l)
              ; (i = i1) → r (j ∨ ~ l)
              ; (j = i1) → ∙-fill₀₁₂₂ p q i l })
            (q i)

  -- b₁ ──────q──(c₂)──r⁻¹───────→ d₃
  -- ↑        │         │          ║
  -- p  ──┐   └────┐    └────┐     ║
  -- │    │        │         │     ║
  -- a₀ ──p──(b₁)──q──(c₂)──r⁻¹──→ d₃
  --
  ∙∙-fill₀₁₃₃ : (p : a ≡ b) (q : b ≡ c) (r : d ≡ c) → Square₀₁₃₃ p q r (p ∙∙ q ∙∙ sym r)
  ∙∙-fill₀₁₃₃ p q r i j =
    hcomp (λ l →
            λ { (i = i0) → p (j ∨ ~ l)
              ; (i = i1) → r (~ l)
              ; (j = i1) → ∙-fill₀₀₂₁ q (sym r) i l })
            (q i)

  -- a₀ ──p──(b₁)──q──(c₂)──r⁻¹──→ d₃
  -- ↑    │        │         │     ↑
  -- p⁻¹  │        └┐        └───  r⁻¹
  -- │  ──┘         │              │
  -- b₁ ────────────q────────────→ c₂
  --
  ∙∙-fill₅₀₃₄ : (p : a ≡ b) (q : b ≡ c) (r : d ≡ c) → Square (sym p) (sym r) q (p ∙∙ q ∙∙ sym r)
  ∙∙-fill₅₀₃₄ p q r i j =
    hcomp (λ k →
            λ { (i = i0) → p (~ (j ∧ k))
              ; (i = i1) → r (~ (j ∧ k))
              ; (j = i0) → q i })
            (q i)

  -- c₂ ──────────r⁻¹───────────→ d₃
  -- ↑             │              ↑
  -- │             └────────────  │
  -- │                            │
  -- q  ────────────────────────  p (b₁) q (c₂) r⁻¹
  -- │                            │
  -- │             ┌────────────  │
  -- │             │              │
  -- b₁ ──────────p⁻¹───────────→ a₀
  --
  ∙∙-fill₅₄₃₀ : (p : a ≡ b) (q : b ≡ c) (r : d ≡ c) → Square q (p ∙∙ q ∙∙ sym r) (sym p) (sym r)
  ∙∙-fill₅₄₃₀ p q r i j =
    hcomp (λ k →
            λ { (j = i0) → p (~ (i ∧ k))
              ; (j = i1) → r (~ (i ∧ k))
              ; (i = i0) → q j })
            (q j)
