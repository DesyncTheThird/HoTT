module En.Prelude.Triangle where

open import En.Prelude.Square public

private
  variable
    A : Type ℓ


module _ where

  open □Wormhole

  △₀₁₂₀→△₀₁₂₂-worm : {a b c : A} (p : a ≡ b) (q : b ≡ c) (r : a ≡ c) → □Wormhole p q r refl p q refl r
  △₀₁₂₀→△₀₁₂₂-worm {a = a} p q r .e₀ _ = a
  △₀₁₂₀→△₀₁₂₂-worm {b = b} p q r .e₁ _ = b
  △₀₁₂₀→△₀₁₂₂-worm {c = c} p q r .e₂ _ = c
  △₀₁₂₀→△₀₁₂₂-worm p q r .e₃ = r
  △₀₁₂₀→△₀₁₂₂-worm p q r .S₀ = ⬭refl₀₁₁₀ p
  △₀₁₂₀→△₀₁₂₂-worm p q r .S₁ = ⬭refl₀₁₁₀ q
  △₀₁₂₀→△₀₁₂₂-worm p q r .S₂ = ⬭refl₀₁₁₁ r
  △₀₁₂₀→△₀₁₂₂-worm p q r .S₃ = ⬭refl₀₀₁₀ r


module _ {a b c : A} {p : a ≡ b} {q : b ≡ c} {r : a ≡ c} where

  △∙→△₀₁₂₀ : Triangle∙ p q r → Triangle₀₁₂₀ p q r
  △∙→△₀₁₂₀ T = flipSquare (compPath→Square (T ∙ lUnit r))

  △₀₁₂₀→△∙ : Triangle₀₁₂₀ p q r → Triangle∙ p q r
  △₀₁₂₀→△∙ T = Square→compPath (flipSquare T) ∙ sym (lUnit r)

  △∙→△₀₁₂₂ : Triangle∙ p q r → Triangle₀₁₂₂ p q r
  △∙→△₀₁₂₂ T = flipSquare (compPath→Square (T ∙ rUnit r))

  △₀₁₂₂→△∙ : Triangle₀₁₂₂ p q r → Triangle∙ p q r
  △₀₁₂₂→△∙ T = Square→compPath (flipSquare T) ∙ sym (rUnit r)

  △∙→△₀₀₂₁ : Triangle∙ p q r → Triangle₀₀₂₁ p q r
  △∙→△₀₀₂₁ T = compPath→Square (T ∙ lUnit r)

  △∙→△₀₂₂₁ : Triangle∙ p q r → Triangle₀₂₂₁ p q r
  △∙→△₀₂₂₁ T = compPath→Square (T ∙ rUnit r)

  △₀₁₂₀→△₀₁₂₂ : Triangle₀₁₂₀ p q r → Triangle₀₁₂₂ p q r
  △₀₁₂₀→△₀₁₂₂ = □-slide (△₀₁₂₀→△₀₁₂₂-worm p q r)

  △₀₁₂₂→△₀₁₂₀ : Triangle₀₁₂₂ p q r → Triangle₀₁₂₀ p q r
  △₀₁₂₂→△₀₁₂₀ = □-slide (□worm-sym (△₀₁₂₀→△₀₁₂₂-worm p q r))

