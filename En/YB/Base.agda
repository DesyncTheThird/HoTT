module En.YB.Base where

open import En.Prelude
open import En.SList.Base
open import En.MG using ( MG*Sq )

-- colored involutive yang–baxter operators

record YBOp {ℓ ℓ'} {El : Type ℓ} (M* : MG*Sq El) (A : Type ℓ') : Type (ℓ-max ℓ ℓ') where
  private
    module M = MG*Sq M*
  field
    [_] : A → El
    σ : (x y : A) → [ x ] M.⊗ [ y ] ≡ [ y ] M.⊗ [ x ]
    σ² : (x y : A) → σ x y ≡ sym (σ y x)
    yb : (x y z : A)
      → ap (M._⊗ [ z ]) (σ x y) ∙ M.α [ y ] [ x ] [ z ] ∙ ap ([ y ] M.⊗_) (σ x z)
        ∙ sym (M.α [ y ] [ z ] [ x ]) ∙ ap (M._⊗ [ x ]) (σ y z)
      ≡ M.α [ x ] [ y ] [ z ] ∙ ap ([ x ] M.⊗_) (σ y z) ∙ sym (M.α [ x ] [ z ] [ y ])
        ∙ ap (M._⊗ [ y ]) (σ x z) ∙ M.α [ z ] [ x ] [ y ] ∙ ap ([ z ] M.⊗_) (σ x y)
        ∙ sym (M.α [ z ] [ y ] [ x ])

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
