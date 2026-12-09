module En.YB.Properties where

open import En.Prelude
open import En.MG using ( MG*Sq )
open import En.YB.Base

module _ {ℓ ℓ'} {El : Type ℓ} {M* : MG*Sq El} {A : Type ℓ'} (Op : YBOp M* A) where

  private
    module M = MG*Sq M*
    module O = YBOp Op
  open YBAct

  YBOp→YBAct : YBAct A El
  YBOp→YBAct ._▸_ x w = O.[ x ] M.⊗ w
  YBOp→YBAct .σ x y = σ▸ M* (O.σ x y)
  YBOp→YBAct .σ² x y w i = σ▸ M* (O.σ² x y i) w
  YBOp→YBAct .yb x y z w = ⬡∙→⬡ (O.yb x y z w)
  YBOp→YBAct .isGpd = M.is-groupoid

module Properties {ℓ ℓ'} {A : Type ℓ} {C : Type ℓ'} (Act : YBAct A C) where

  open YBAct Act

  σσ : (x y : A) (w : C) → σ x y w ∙ σ y x w ≡ refl
  σσ x y w = ap (σ x y w ∙_) (σ² y x w) ∙ rCancel (σ x y w)

open Properties public
