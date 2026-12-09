module En.MG where

open import En.Prelude
import En.SMG as S hiding ( SMG* ; SMG*Fun )

record MG*Sq {ℓ} (El : Type ℓ) : Type ℓ where
  no-eta-equality
  field
    𝕀 : El
    _⊗_ : El → El → El
  field
    α : (X Y Z : El) → (X ⊗ Y) ⊗ Z ≡ X ⊗ (Y ⊗ Z)
    Λ : (X : El) → 𝕀 ⊗ X ≡ X
    ρ : (X : El) → X ⊗ 𝕀 ≡ X
  field
    ▽ : (X Y : El) → Triangle₀₂₂₁ (sym (α X 𝕀 Y)) (ap (_⊗ Y) (ρ X)) (ap (X ⊗_) (Λ Y))

    ⬠₌ : (W X Y Z : El)
        → ((W ⊗ X) ⊗ Y) ⊗ Z ≡ W ⊗ (X ⊗ (Y ⊗ Z))
    ⬠₁ : (W X Y Z : El)
        → Triangle₀₁₂₀ (sym (α (W ⊗ X) Y Z)) (⬠₌ W X Y Z) (α W X (Y ⊗ Z))
    ⬠₂ : (W X Y Z : El)
        → Square (ap (_⊗ Z) (α W X Y)) (sym (ap (W ⊗_) (α X Y Z))) (⬠₌ W X Y Z) (α W (X ⊗ Y) Z)

    is-groupoid : isGroupoid El

open MG*Sq public

record MG*Fun*Sq {ℓ₁ ℓ₂}
  {A : Type ℓ₁} (A* : MG*Sq A)
  {B : Type ℓ₂} (B* : MG*Sq B)
  (f : A → B) : Type (ℓ-max ℓ₁ ℓ₂) where
  private
    module A = MG*Sq A*
    module B = MG*Sq B*
  field
    -𝕀 : f A.𝕀 ≡ B.𝕀
    -⊗ : (X Y : A) → f (X A.⊗ Y) ≡ f X B.⊗ f Y
  field
    -α₌ : (X Y Z : A)
        → f (X A.⊗ Y) B.⊗ f Z ≡ f X B.⊗ f (Y A.⊗ Z)
    -α₁ : (X Y Z : A)
        → Square
            (-⊗ (X A.⊗ Y) Z)
            (-⊗ X (Y A.⊗ Z))
            (ap f (A.α X Y Z))
            (-α₌ X Y Z)
    -α₂ : (X Y Z : A)
        → Square
            (ap (B._⊗ f Z) (-⊗ X Y))
            (ap (f X B.⊗_) (-⊗ Y Z))
            (-α₌ X Y Z)
            (B.α (f X) (f Y) (f Z))
    -Λ : (X : A)
        → Square
            (-⊗ A.𝕀 X)
            (sym (B.Λ (f X)))
            (ap f (A.Λ X))
            (ap (B._⊗ f X) -𝕀)
    -ρ : (X : A)
        → Square
            (-⊗ X A.𝕀)
            (sym (B.ρ (f X)))
            (ap f (A.ρ X))
            (ap (f X B.⊗_) -𝕀)

open MG*Fun*Sq public

SMG*Sq→MG*Sq : ∀ {ℓ} {El : Type ℓ} → S.SMG*Sq El → MG*Sq El
SMG*Sq→MG*Sq B* .𝕀 = B* .S.𝕀
SMG*Sq→MG*Sq B* ._⊗_ = B* .S._⊗_
SMG*Sq→MG*Sq B* .α = B* .S.α
SMG*Sq→MG*Sq B* .Λ = B* .S.Λ
SMG*Sq→MG*Sq B* .ρ = B* .S.ρ
SMG*Sq→MG*Sq B* .▽ = B* .S.▽
SMG*Sq→MG*Sq B* .⬠₌ = B* .S.⬠₌
SMG*Sq→MG*Sq B* .⬠₁ = B* .S.⬠₁
SMG*Sq→MG*Sq B* .⬠₂ = B* .S.⬠₂
SMG*Sq→MG*Sq B* .is-groupoid = B* .S.is-groupoid

SMG*Fun*Sq→MG*Fun*Sq : ∀ {ℓ₁ ℓ₂}
  {A : Type ℓ₁} {A* : S.SMG*Sq A} {B : Type ℓ₂} {B* : S.SMG*Sq B} {f : A → B}
  → S.SMG*Fun*Sq A* B* f → MG*Fun*Sq (SMG*Sq→MG*Sq A*) (SMG*Sq→MG*Sq B*) f
SMG*Fun*Sq→MG*Fun*Sq f* .-𝕀 = f* .S.-𝕀
SMG*Fun*Sq→MG*Fun*Sq f* .-⊗ = f* .S.-⊗
SMG*Fun*Sq→MG*Fun*Sq f* .-α₌ = f* .S.-α₌
SMG*Fun*Sq→MG*Fun*Sq f* .-α₁ = f* .S.-α₁
SMG*Fun*Sq→MG*Fun*Sq f* .-α₂ = f* .S.-α₂
SMG*Fun*Sq→MG*Fun*Sq f* .-Λ = f* .S.-Λ
SMG*Fun*Sq→MG*Fun*Sq f* .-ρ = f* .S.-ρ

Endo* : ∀ {ℓ} {X : Type ℓ} → isGroupoid X → MG*Sq (X → X)
Endo* isGroupoidX .𝕀 = idfun _
Endo* isGroupoidX ._⊗_ f g = f ∘ g
Endo* isGroupoidX .α f g h = refl
Endo* isGroupoidX .Λ f = refl
Endo* isGroupoidX .ρ f = refl
Endo* isGroupoidX .▽ f g = refl
Endo* isGroupoidX .⬠₌ f g h k = refl
Endo* isGroupoidX .⬠₁ f g h k = refl
Endo* isGroupoidX .⬠₂ f g h k = refl
Endo* isGroupoidX .is-groupoid = isGroupoidΠ λ _ → isGroupoidX
