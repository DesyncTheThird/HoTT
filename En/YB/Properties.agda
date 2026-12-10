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

module _ {ℓ ℓ'} {A : Type ℓ} {C : Type ℓ'} (Act : YBAct A C) where

  idYBActHom : YBActHom Act Act (idfun C)
  idYBActHom .-▸ x w = refl
  idYBActHom .-σ x y w = ⬡∙→⬡₀₂₃₅ (⬡∙∙→⬡∙ (⬡refl₀₀₀₁₁₁ (YBAct.σ Act x y w)))

module _ {ℓ ℓ' ℓ''} {A : Type ℓ} {C : Type ℓ'} {D : Type ℓ''}
  {ActC : YBAct A C} {ActD : YBAct A D} {f : C → D} where

  private
    module C = YBAct ActC
    module D = YBAct ActD

  YBActHom≡ : {h h' : YBActHom ActC ActD f} → (∀ x w → h .-▸ x w ≡ h' .-▸ x w) → h ≡ h'
  YBActHom≡ {h} {h'} e i .-▸ x w = e x w i
  YBActHom≡ {h} {h'} e i .-σ =
    isProp→PathP
      {B = λ i → (x y : A) (w : C)
        → Hexagon₀₂₃₅ (e x (y C.▸ w) i) (ap (x D.▸_) (e y w i)) (D.σ x y (f w))
                      (ap (y D.▸_) (e x w i)) (e y (x C.▸ w) i) (ap f (C.σ x y w))}
      (λ i → isPropΠ3 λ _ _ _ → isGroupoid→isPropSquare D.isGpd)
      (h .-σ) (h' .-σ) i
