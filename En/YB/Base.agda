module En.YB.Base where

open import En.Prelude
open import En.SList.Base
open import En.MG using ( MG*Sq )

-- left swap

module _ {ℓ} {El : Type ℓ} (M* : MG*Sq El) where

  private
    module M = MG*Sq M*

  σ▸ : {a b : El} → a M.⊗ b ≡ b M.⊗ a → (w : El) → a M.⊗ (b M.⊗ w) ≡ b M.⊗ (a M.⊗ w)
  σ▸ {a} {b} s w = sym (M.α a b w) ∙∙ ap (M._⊗ w) s ∙∙ M.α b a w

-- colored involutive yang–baxter operators

record YBOp {ℓ ℓ'} {El : Type ℓ} (M* : MG*Sq El) (A : Type ℓ') : Type (ℓ-max ℓ ℓ') where
  private
    module M = MG*Sq M*
  field
    [_] : A → El
    σ : (x y : A) → [ x ] M.⊗ [ y ] ≡ [ y ] M.⊗ [ x ]
    σ² : (x y : A) → σ x y ≡ sym (σ y x)
    yb : (x y z : A) (w : El)
      → Hexagon∙ (σ▸ M* (σ x y) ([ z ] M.⊗ w)) (ap ([ y ] M.⊗_) (σ▸ M* (σ x z) w)) (σ▸ M* (σ y z) ([ x ] M.⊗ w))
          (ap ([ z ] M.⊗_) (σ▸ M* (σ x y) w)) (σ▸ M* (σ x z) ([ y ] M.⊗ w)) (ap ([ x ] M.⊗_) (σ▸ M* (σ y z) w))

-- yang–baxter operators acting on a groupoid

record YBAct {ℓ ℓ'} (A : Type ℓ) (C : Type ℓ') : Type (ℓ-max ℓ ℓ') where
  infixr 5 _▸_
  field
    _▸_ : A → C → C
    σ : (x y : A) (w : C) → x ▸ y ▸ w ≡ y ▸ x ▸ w
    σ² : (x y : A) (w : C) → σ x y w ≡ sym (σ y x w)
    yb : (x y z : A) (w : C)
      → Hexagon (σ x y (z ▸ w)) (ap (y ▸_) (σ x z w)) (σ y z (x ▸ w))
          (ap (z ▸_) (σ x y w)) (σ x z (y ▸ w)) (ap (x ▸_) (σ y z w))
    isGpd : isGroupoid C

record YBActHom {ℓ ℓ' ℓ''} {A : Type ℓ} {C : Type ℓ'} {D : Type ℓ''}
  (ActC : YBAct A C) (ActD : YBAct A D) (f : C → D) : Type (ℓ-max ℓ (ℓ-max ℓ' ℓ'')) where
  private
    module C = YBAct ActC
    module D = YBAct ActD
  field
    -▸ : (x : A) (w : C) → f (x C.▸ w) ≡ x D.▸ f w
    -σ : (x y : A) (w : C)
      → Square
          (-▸ x (y C.▸ w) ∙ ap (x D.▸_) (-▸ y w))
          (-▸ y (x C.▸ w) ∙ ap (y D.▸_) (-▸ x w))
          (ap f (C.σ x y w))
          (D.σ x y (f w))

open YBActHom public

module _ {ℓ} {A : Type ℓ} where

  open YBAct

  SListYBAct : YBAct A (SList A)
  SListYBAct ._▸_ = _::_
  SListYBAct .σ = swap
  SListYBAct .σ² = swap²
  SListYBAct .yb = SList-hexagon
  SListYBAct .isGpd = is-groupoid

module YBAct⊳ {ℓ ℓ'} {A : Type ℓ} {C : Type ℓ'} (Act : YBAct A C) where

  open YBAct Act

  private
    module H (x y z : A) (w : C) = Hexagon (yb x y z w)

  infixr 5 _⊳_

  _⊳_ : SList A → C → C
  xs ⊳ w = SListRec.rec w _▸_ σ σ² H.⬡₌ H.⬡₁ H.⬡₂ isGpd xs

open YBAct⊳ public
