module En.Prelude.Bigon where

open import En.Prelude.Triangle public

private
  variable
    A : Type ℓ


module _ {a b : A} {p q : a ≡ b} where

  ⬭→⬭₀₁₁₀ : Bigon p q → Bigon₀₁₁₀ p q
  ⬭→⬭₀₁₁₀ B = B

  ⬭₀₁₁₀→⬭ : Bigon₀₁₁₀ p q → Bigon p q
  ⬭₀₁₁₀→⬭ B = B

  ⬭→⬭₀₀₁₁ : Bigon p q → Bigon₀₀₁₁ p q
  ⬭→⬭₀₀₁₁ B i j = B (~ j) i

  ⬭₀₀₁₁→⬭ : Bigon₀₀₁₁ p q → Bigon p q
  ⬭₀₀₁₁→⬭ B j i = B i (~ j)

  ⬭₀₁₁₀→⬭₀₁₁₁ : Bigon₀₁₁₀ p q → Bigon₀₁₁₁ p q
  ⬭₀₁₁₀→⬭₀₁₁₁ = △₀₁₂₀→△₀₁₂₂

  ⬭₀₁₁₁→⬭₀₁₁₀ : Bigon₀₁₁₁ p q → Bigon₀₁₁₀ p q
  ⬭₀₁₁₁→⬭₀₁₁₀ = △₀₁₂₂→△₀₁₂₀

  ⬭₀₀₁₁→⬭₀₀₁₀ : Bigon₀₀₁₁ p q → Bigon₀₀₁₀ p q
  ⬭₀₀₁₁→⬭₀₀₁₀ = △₀₁₂₂→△₀₁₂₀

  ⬭₀₀₁₀→⬭₀₀₁₁ : Bigon₀₀₁₀ p q → Bigon₀₀₁₁ p q
  ⬭₀₀₁₀→⬭₀₀₁₁ = △₀₁₂₀→△₀₁₂₂

  ⬭→⬭₀₁₁₁ : Bigon p q → Bigon₀₁₁₁ p q
  ⬭→⬭₀₁₁₁ = ⬭₀₁₁₀→⬭₀₁₁₁ ∘ ⬭→⬭₀₁₁₀

  ⬭₀₁₁₁→⬭ : Bigon₀₁₁₁ p q → Bigon p q
  ⬭₀₁₁₁→⬭ = ⬭₀₁₁₀→⬭ ∘ ⬭₀₁₁₁→⬭₀₁₁₀

  ⬭→⬭₀₀₁₀ : Bigon p q → Bigon₀₀₁₀ p q
  ⬭→⬭₀₀₁₀ = ⬭₀₀₁₁→⬭₀₀₁₀ ∘ ⬭→⬭₀₀₁₁

  ⬭₀₀₁₀→⬭ : Bigon₀₀₁₀ p q → Bigon p q
  ⬭₀₀₁₀→⬭ = ⬭₀₀₁₁→⬭ ∘ ⬭₀₀₁₀→⬭₀₀₁₁

  --    ──p₀──→             ──q₁──→
  -- a₀         b₁   ↦   a₀         b₁
  --    ──q₁──→             ──p₀──→
  --
  ⬭-flip : Bigon p q → Bigon q p
  ⬭-flip B = sym B

  --    ──p₀──→             ──q₁⁻¹──→
  -- a₀         b₁   ↦   b₀           a₁
  --    ──q₁──→             ──p₀⁻¹──→
  --
  ⬭-rot : Bigon p q → Bigon (sym q) (sym p)
  ⬭-rot B = ap sym (sym B)

  --    ──p₀'──→
  -- a₀ ──p₀───→ b₁
  --    ──q₁───→
  --
  _⬭∙₀⬭_ : {p' : a ≡ b} → Bigon p q → Bigon p p' → Bigon p' q
  B ⬭∙₀⬭ B' = sym B' ∙ B

  --    ──p₀───→
  -- a₀ ──q₁───→ b₁
  --    ──q₁'──→
  --
  _⬭∙₁⬭_ : {q' : a ≡ b} → Bigon p q → Bigon q q' → Bigon p q'
  B ⬭∙₁⬭ B' = B ∙ B'

module _ {a b : A} where

  --    ───────p────────→          b₁ ══════════ b₁
  -- a₀     ·   ·   ·     b₁       ↑  ─────────  ↑
  --    ───────p────────→      ↦   p  ─────────  p
  --                               │  ─────────  │
  --                               a₀ ══════════ a₀
  --
  ⬭→⬭₀₁₁₀-refl : (p : a ≡ b) → ⬭→⬭₀₁₁₀ (refl {x = p}) ≡ ⬭refl₀₁₁₀ p
  ⬭→⬭₀₁₁₀-refl p = refl

  --    ───────p────────→          a₀ ────p────→ b₁
  -- a₀     ·   ·   ·     b₁       ║   │  │  │   ║
  --    ───────p────────→      ↦   ║   │  │  │   ║
  --                               ║   │  │  │   ║
  --                               a₀ ────p────→ b₁
  --
  ⬭→⬭₀₀₁₁-refl : (p : a ≡ b) → ⬭→⬭₀₀₁₁ (refl {x = p}) ≡ ⬭refl₀₀₁₁ p
  ⬭→⬭₀₀₁₁-refl p = refl

  --    ───────p────────→          b₁ ══════════ b₁
  -- a₀     ·   ·   ·     b₁       ↑  ───────┐   ║
  --    ───────p────────→      ↦   p  ────┐  │   ║
  --                               │  ─┐  │  │   ║
  --                               a₀ ────p────→ b₁
  --
  ⬭→⬭₀₁₁₁-refl : (p : a ≡ b) → ⬭→⬭₀₁₁₁ (refl {x = p}) ≡ ⬭refl₀₁₁₁ p
  ⬭→⬭₀₁₁₁-refl p = □-slide-uniq _ (λ k i j → ⬭refl₀₀₁₀ (⬭refl₀₁₁₁ p j) k i)

  --    ───────p────────→          a₀ ────p────→ b₁
  -- a₀     ·   ·   ·     b₁       ║   │  │  └─  ↑
  --    ───────p────────→      ↦   ║   │  └────  p
  --                               ║   └───────  │
  --                               a₀ ══════════ a₀
  --
  ⬭→⬭₀₀₁₀-refl : (p : a ≡ b) → ⬭→⬭₀₀₁₀ (refl {x = p}) ≡ ⬭refl₀₀₁₀ p
  ⬭→⬭₀₀₁₀-refl p = □-slide-uniq _ (λ k i j → symP (⬭refl₀₁₁₁ (⬭refl₀₀₁₀ p i)) k j)

module _ {a b : A} {p q : a ≡ b} where

  ⬭₀₁₁₀≃⬭ : Bigon₀₁₁₀ p q ≃ Bigon p q
  ⬭₀₁₁₀≃⬭ = isoEquiv ⬭₀₁₁₀→⬭ ⬭→⬭₀₁₁₀ ((λ _ → refl) , (λ _ → refl))

  ⬭₀₀₁₁≃⬭ : Bigon₀₀₁₁ p q ≃ Bigon p q
  ⬭₀₀₁₁≃⬭ = isoEquiv ⬭₀₀₁₁→⬭ ⬭→⬭₀₀₁₁ ((λ _ → refl) , (λ _ → refl))

  ⬭₀₁₁₁≃⬭₀₁₁₀ : Bigon₀₁₁₁ p q ≃ Bigon₀₁₁₀ p q
  ⬭₀₁₁₁≃⬭₀₁₁₀ = □-slide≃ (□worm-sym (△₀₁₂₀→△₀₁₂₂-worm p refl q))

  ⬭₀₀₁₀≃⬭₀₀₁₁ : Bigon₀₀₁₀ p q ≃ Bigon₀₀₁₁ p q
  ⬭₀₀₁₀≃⬭₀₀₁₁ = □-slide≃ (△₀₁₂₀→△₀₁₂₂-worm refl p q)
