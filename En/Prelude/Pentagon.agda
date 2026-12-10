module En.Prelude.Pentagon where

open import En.Prelude.Bigon public

private
  variable
    A : Type ℓ

module _ {a b c d e : A} {p : a ≡ b} {q : b ≡ c} {r : d ≡ c} {s : e ≡ d} {t : a ≡ e} where

  ⬠∙→⬠₀₁₂₃ : Pentagon∙ p q r s t → ⬠₀₁₂₃ p q r s t
  ⬠∙→⬠₀₁₂₃ P i j =
    hcomp (λ k →
             λ { (i = i0) → p (j ∧ k)
               ; (i = i1) → r (j ∨ ~ k)
               ; (j = i0) → □-slide (□worm (λ _ _ → a) (λ i k → (t ∙ s) i)
                                           (λ i k → r (~ i)) (λ i k → assoc t s r (~ k) i))
                                    (□-symⱼ (∙-fill₀₀₂₁ (t ∙ s) r)) i k
               ; (j = i1) → ∙-fill₀₁₂₂ p q i (~ k) })
             (P (~ j) i)

  --                                  b₁
  --                                 ^  \
  -- b₁ ─────q₁──────→ c₂           /    q₁
  -- ↑                 ↑           p₀     \
  -- p₀     ₀₁₂₃       r₂         /        v
  -- │                 │    ↦   a₀          c₂
  -- a₀ ──t₄──∙──s₃──→ d₃       │     ∙     ↑
  --                            t₄          r₂
  --                            ↓           │
  --                            e₄ ──s₃───→ d₃
  --
  ⬠₀₁₂₃→⬠∙ : ⬠₀₁₂₃ p q r s t → Pentagon∙ p q r s t
  ⬠₀₁₂₃→⬠∙ S = □→□∙ S ∙ sym (assoc t s r)

  --       b₁
  --      ^  \
  --     /    q₁          d₃ ────r₂────→ c₂
  --    p₀     \          ↑              ↑
  --   /        v         t₄ ∙ s₃  ₀₃₂₁  q₁
  -- a₀          c₂   ↦   │              │
  -- │     ∙     ↑        a₀ ────p₀────→ b₁
  -- t₄          r₂
  -- ↓           │
  -- e₄ ──s₃───→ d₃
  --
  ⬠∙→⬠₀₃₂₁ : Pentagon∙ p q r s t → ⬠₀₃₂₁ p q r s t
  ⬠∙→⬠₀₃₂₁ P = flipSquare (⬠∙→⬠₀₁₂₃ P)

  --                               b₁
  --                              ^  \
  -- d₃ ────r₂────→ c₂           /    q₁
  -- ↑              ↑           p₀     \
  -- t₄ ∙ s₃  ₀₃₂₁  q₁         /        v
  -- │              │    ↦   a₀          c₂
  -- a₀ ────p₀────→ b₁       │     ∙     ↑
  --                         t₄          r₂
  --                         ↓           │
  --                         e₄ ──s₃───→ d₃
  --
  ⬠₀₃₂₁→⬠∙ : ⬠₀₃₂₁ p q r s t → Pentagon∙ p q r s t
  ⬠₀₃₂₁→⬠∙ S = ⬠₀₁₂₃→⬠∙ (flipSquare S)

  --       b₁
  --      ^  \
  --     /    q₁          b₁ ────q₁────→ c₂
  --    p₀     \          ↑              ↑
  --   /        v         p₀    ₀₁₂₄     s₃ ∙ r₂
  -- a₀          c₂   ↦   │              │
  -- │     ∙     ↑        a₀ ────t₄────→ e₄
  -- t₄          r₂
  -- ↓           │
  -- e₄ ──s₃───→ d₃
  --
  ⬠∙→⬠₀₁₂₄ : Pentagon∙ p q r s t → ⬠₀₁₂₄ p q r s t
  ⬠∙→⬠₀₁₂₄ = □∙→□
