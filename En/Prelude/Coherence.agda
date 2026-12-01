module En.Prelude.Coherence where

open import En.Prelude.Base public

private
  variable
    A : Type ℓ
    B : Type ℓ'

Triangle→compPath₀ : {a b d : A} {p : a ≡ b} {q : a ≡ d} {s : b ≡ d} → Square refl s p q → p ∙ s ≡ q
Triangle→compPath₀ {q = q} sq = Square→compPath sq ∙ sym (lUnit q)

Triangle→compPath₁ : {a b c d : A} {p : a ≡ b} {q : c ≡ b} {r : a ≡ c} → Square r refl p q → p ≡ r ∙ q
Triangle→compPath₁ {p = p} sq = rUnit p ∙ Square→compPath sq

Triangle→compPath₂ : {a b d : A} {q : b ≡ d} {r : a ≡ b} {s : a ≡ d}
    → Square r s refl q → s ≡ r ∙ q
Triangle→compPath₂ {s = s} sq = lUnit s ∙ Square→compPath sq

Triangle→compPath₃ : {a b c : A} {p : a ≡ c} {r : a ≡ b} {s : c ≡ b}
    → Square r s p refl → p ∙ s ≡ r
Triangle→compPath₃ {r = r} sq = Square→compPath sq ∙ sym (rUnit r)

compPath→Triangle₀ : {a b c : A} {p : a ≡ c} {r : a ≡ b} {s : c ≡ b}
    (γ : p ∙ s ≡ r) → Square refl s p r
compPath→Triangle₀ {r = r} γ = compPath→Square (γ ∙ lUnit r)

compPath→Triangle₃ : {a b c : A} {p : a ≡ c} {r : a ≡ b} {s : c ≡ b}
    (γ : p ∙ s ≡ r) → Square r s p refl
compPath→Triangle₃ {r = r} γ = compPath→Square (γ ∙ rUnit r)
