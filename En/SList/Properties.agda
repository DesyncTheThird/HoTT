module En.SList.Properties where

open import En.Prelude
open import En.SList.Base
open import En.SList.0Cells
open import En.SList.1Cells
open import En.SList.2Cells
import En.SMG as S hiding (SMG* ; SMG*Fun)
import En.MG as M
open import En.SMG.Free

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
SList* A .S.⬡₌ = sorry -- TODO: hexagon ⬡₌ for SList*
SList* A .S.⬡₁ = sorry -- TODO: hexagon ⬡₁ for SList*
SList* A .S.⬡₂ = sorry -- TODO: hexagon ⬡₂ for SList*
SList* A .S.β² = sorry -- TODO: symmetry involution β² for SList*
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

    _♯ : SList A → B
    _♯ =
      SListElim.elim (λ _ → B)
        B.𝕀
        (λ x b → f x B.⊗ b)
        (λ x y {xs} b →
          swap12 x y b)
        (λ x y {xs} b i →
          f x B.⊗ (f y B.⊗ b) ≡⟨ sym (B.α (f x) (f y) b) ⟩∙∙
          (f x B.⊗ f y) B.⊗ b ≡⟨ ap (B._⊗ b) (B.β² (f x) (f y) i) ⟩∙∙
          (f y B.⊗ f x) B.⊗ b ≡⟨ B.α (f y) (f x) b ⟩∙∙
          f y B.⊗ (f x B.⊗ b) ∎∙∙)
        (λ x y z {xs} b → Hexagon.⬡₌ (hex x y z b))
        (λ x y z {xs} b → Hexagon.⬡₁ (hex x y z b))
        (λ x y z {xs} b → Hexagon.⬡₂ (hex x y z b))
        (λ _ → B.is-groupoid)
      where
        swap12 : (x y : A) (b : B) → (f x B.⊗ (f y B.⊗ b)) ≡ (f y B.⊗ (f x B.⊗ b))
        swap12 x y b =
          f x B.⊗ (f y B.⊗ b) ≡⟨ sym (B.α (f x) (f y) b) ⟩∙∙
          (f x B.⊗ f y) B.⊗ b ≡⟨ ap (B._⊗ b) (B.β (f x) (f y)) ⟩∙∙
          (f y B.⊗ f x) B.⊗ b ≡⟨ B.α (f y) (f x) b ⟩∙∙
          f y B.⊗ (f x B.⊗ b) ∎∙∙
        swap12-⬡ : (x y z : A) (b : B)
          → Hexagon∙
              (swap12 x y (f z B.⊗ b)) (ap (f y B.⊗_) (swap12 x z b)) (swap12 y z (f x B.⊗ b))
              (ap (f z B.⊗_) (swap12 x y b)) (swap12 x z (f y B.⊗ b)) (ap (f x B.⊗_) (swap12 y z b))
        swap12-⬡ = sorry
          -- TODO: ⬡₂ case of SList ♯
          -- should use ⬡₁, ⬡₂, β-nat, α-nat and the pentagon
        hex : (x y z : A) (b : B)
          → Hexagon
              (swap12 x y (f z B.⊗ b)) (ap (f y B.⊗_) (swap12 x z b)) (swap12 y z (f x B.⊗ b))
              (ap (f z B.⊗_) (swap12 x y b)) (swap12 x z (f y B.⊗ b)) (ap (f x B.⊗_) (swap12 y z b))
        hex x y z b = ⬡∙→⬡ (swap12-⬡ x y z b)

    opaque
      ♯-⊗ : (xs ys : SList A) → (xs ++ ys) ♯ ≡ (xs ♯) B.⊗ (ys ♯)
      ♯-⊗ xs ys =
        SListElimSet.elim (λ xs → (xs ++ ys) ♯ ≡ (xs ♯) B.⊗ (ys ♯))
          (sym (B.Λ (ys ♯)))
          (λ x {xs} p → ap (f x B.⊗_) p ∙ sym (B.α (f x) (xs ♯) (ys ♯)))
          sorry
          -- TODO: swap case of SList ♯ preserves ⊗
          --  naturality of swap12 against α and β
          (λ xs → B.is-groupoid _ _)
          xs

    opaque
      unfolding ♯-⊗
      ♯-Λ : (X : SList A) → ♯-⊗ nil X ≡ sym (B.Λ (X ♯))
      ♯-Λ X = refl

    _♯* : S.SMG*Fun*Sq (SList* A) B* _♯
    _♯* .S.-𝕀 = refl
    _♯* .S.-⊗ = ♯-⊗
    _♯* .S.-α₌ X Y Z =
      ((X ++ Y) ♯) B.⊗ (Z ♯) ≡⟨ sym (_♯* .S.-⊗ (X ++ Y) Z) ⟩∙∙
      ((X ++ Y) ++ Z) ♯ ≡⟨ ap _♯ (++-α X Y Z) ⟩∙∙
      (X ++ (Y ++ Z)) ♯ ≡⟨ _♯* .S.-⊗ X (Y ++ Z) ⟩∙∙
      (X ♯) B.⊗ ((Y ++ Z) ♯) ∎∙∙
    _♯* .S.-α₁ X Y Z =
      doubleCompPath-filler (sym (_♯* .S.-⊗ (X ++ Y) Z)) (ap _♯ (++-α X Y Z)) (_♯* .S.-⊗ X (Y ++ Z))
    _♯* .S.-α₂ = sorry
      -- TODO: SList ♯ preserves α (-α₂)
    _♯* .S.-Λ X = ♯-Λ X
    _♯* .S.-ρ = sorry
      -- TODO: SList ♯ preserves ρ
    _♯* .S.-β = sorry
      -- TODO: SList ♯ preserves β

  _♭ : Σ (SList A → B) (S.SMG*Fun*Sq (SList* A) B*) → (A → B)
  _♭ g = g .fst ∘ [_]

  ♭♯ : (f : A → B) → (f ♯ , f ♯*) ♭ ≡ f
  ♭♯ f = funExt (B.ρ ∘ f)

  ♯♭ : (g : Σ (SList A → B) (S.SMG*Fun*Sq (SList* A) B*)) → (g ♭ ♯ , g ♭ ♯*) ≡ g
  ♯♭ = sorry
    -- TODO: SList ♯ after ♭
    --  S.SMG*Fun*Sq≡ with nat by SListElimSet, as FSMG ♯-uniq and ♭-retract

  univ : isEquiv _♭
  univ = isoToIsEquiv (iso _♭ (λ f → f ♯ , f ♯*) ♭♯ ♯♭)

isFreeSList : isFreeSMG (SList* A) [_] ℓ'
isFreeSList {A = A} B B* = Univ.univ A B B*
