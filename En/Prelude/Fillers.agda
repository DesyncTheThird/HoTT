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
