module En.SList.Properties where

open import En.Prelude
open import En.SList.Base
open import En.SList.0Cells
open import En.SList.1Cells
open import En.SList.2Cells
import En.SMG as S hiding (SMG* ; SMG*Fun)
import En.MG as M
open import En.SMG.Free
open import En.YB.SMG
open import En.YB.Base using ( module YBAct⊳ )
open import En.YB.Braid using ( module Braid )
open import En.YB.Free using ( -⊳ )

private
  variable
    A : Type ℓ

SList* : ∀ {ℓ} (A : Type ℓ) → S.SMG*Sq (SList A)
SList* A .S.𝕀 = nil
SList* A .S._⊗_ = _++_
SList* A .S.α = ++-α
SList* A .S.Λ = ++-Λ
SList* A .S.ρ = ++-ρ
SList* A .S.β = ++-β
SList* A .S.▽ = ++-▽
SList* A .S.⬠₌ = ++-⬠₌
SList* A .S.⬠₁ = ++-⬠₁
SList* A .S.⬠₂ = ++-⬠₂
SList* A .S.⬡₌ = ++-⬡₌
SList* A .S.⬡₁ = ++-⬡₁
SList* A .S.⬡₂ = ++-⬡₂
SList* A .S.β² = ++-β²
SList* A .S.is-groupoid = is-groupoid

SListMG* : ∀ {ℓ} (A : Type ℓ) → M.MG*Sq (SList A)
SListMG* A .M.𝕀 = nil
SListMG* A .M._⊗_ = _++_
SListMG* A .M.α = ++-α
SListMG* A .M.Λ = ++-Λ
SListMG* A .M.ρ = ++-ρ
SListMG* A .M.▽ = ++-▽
SListMG* A .M.⬠₌ = ++-⬠₌
SListMG* A .M.⬠₁ = ++-⬠₁
SListMG* A .M.⬠₂ = ++-⬠₂
SListMG* A .M.is-groupoid = is-groupoid

-- singletons

[_] : A → SList A
[ x ] = x :: nil

-- universal property

module Univ {ℓ₁ ℓ₂} (A : Type ℓ₁) (B : Type ℓ₂) (B* : S.SMG*Sq B) where

  module B = S.SMG*Sq B*

  module _ (f : A → B) where

    private
      Act = SMGYBAct B* f
      module Act where
        open YBAct⊳ Act public
        open Braid Act public

    _♯ : SList A → B
    xs ♯ = xs Act.⊳ B.𝕀

    opaque
      ♯-⊗ : (xs ys : SList A) → (xs ++ ys) ♯ ≡ (xs ♯) B.⊗ (ys ♯)
      ♯-⊗ xs ys =
        Act.⊳-++ xs ys B.𝕀 ∙ ap (xs Act.⊳_) (sym (B.Λ (ys ♯))) ∙ sym (-⊳ (⊗-hom B* f (ys ♯)) xs B.𝕀)

    opaque
      unfolding ♯-⊗
      ♯-Λ : (X : SList A) → ♯-⊗ nil X ≡ sym (B.Λ (X ♯))
      ♯-Λ X = sym (lUnit _) ∙ sym (rUnit _)

    _♯* : S.SMG*Fun*Sq (SList* A) B* _♯
    _♯* .S.-𝕀 = refl
    _♯* .S.-⊗ = ♯-⊗
    _♯* .S.-α₌ X Y Z =
      ((X ++ Y) ♯) B.⊗ (Z ♯) ≡⟨ sym (_♯* .S.-⊗ (X ++ Y) Z) ⟩∙∙
      ((X ++ Y) ++ Z) ♯ ≡⟨ ap _♯ (++-α X Y Z) ⟩∙∙
      (X ++ (Y ++ Z)) ♯ ≡⟨ _♯* .S.-⊗ X (Y ++ Z) ⟩∙∙
      (X ♯) B.⊗ ((Y ++ Z) ♯) ∎∙∙
    _♯* .S.-α₁ X Y Z =
      ∙∙-fill₅₀₃₄ (sym (_♯* .S.-⊗ (X ++ Y) Z)) (ap _♯ (++-α X Y Z)) (sym (_♯* .S.-⊗ X (Y ++ Z)))
    _♯* .S.-α₂ = sorry
      -- TODO: SList ♯ preserves α (-α₂)
      --  SListElimProp on X, cons from -⊳ on cons, ⊗-hom's -▸ = α and B.⬠
    _♯* .S.-Λ X = ♯-Λ X
    _♯* .S.-ρ = sorry
      -- TODO: SList ♯ preserves ρ
      --  SListElimProp on X, cons from ⊗-hom at 𝕀 and Kelly's Λ/α coherence in B
    _♯* .S.-β = sorry
      -- TODO: SList ♯ preserves β
      --  SListElimProp on X, on generators β is τ (f x) (f y) B.𝕀

  _♭ : Σ (SList A → B) (S.SMG*Fun*Sq (SList* A) B*) → (A → B)
  _♭ g = g .fst ∘ [_]

  ♭♯ : (f : A → B) → (f ♯ , f ♯*) ♭ ≡ f
  ♭♯ f = funExt (B.ρ ∘ f)

  ♯♭ : (g : Σ (SList A → B) (S.SMG*Fun*Sq (SList* A) B*)) → (g ♭ ♯ , g ♭ ♯*) ≡ g
  ♯♭ = sorry
    -- TODO: SList ♯ after ♭ using YBAct homs

  univ : isEquiv _♭
  univ = isoToIsEquiv (iso _♭ (λ f → f ♯ , f ♯*) ♭♯ ♯♭)

isFreeSList : isFreeSMG (SList* A) [_] ℓ'
isFreeSList {A = A} B B* = Univ.univ A B B*
