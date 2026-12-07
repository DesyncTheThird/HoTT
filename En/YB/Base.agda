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

SListYBAct : ∀ {ℓ} {A : Type ℓ} → YBAct A (SList A)
SListYBAct .YBAct._▸_ = _::_
SListYBAct .YBAct.σ = swap
SListYBAct .YBAct.σ² = swap²
SListYBAct .YBAct.yb = SList-hexagon
SListYBAct .YBAct.isGpd = is-groupoid

module YBActBase {ℓ ℓ'} {A : Type ℓ} {C : Type ℓ'} (Act : YBAct A C) where

  open YBAct Act

  infixr 5 _⊳_

  _⊳_ : SList A → C → C
  xs ⊳ w =
    SListRec.rec w _▸_ σ σ² (λ x y z a → yb x y z a .Hexagon.⬡₌)
      (λ x y z a → yb x y z a .Hexagon.⬡₁) (λ x y z a → yb x y z a .Hexagon.⬡₂) isGpd xs

open YBActBase public
