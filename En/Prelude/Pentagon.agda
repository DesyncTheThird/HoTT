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
