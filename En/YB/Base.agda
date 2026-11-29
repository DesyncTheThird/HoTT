module En.YB.Base where

open import En.Prelude
open import En.SList.Base
open import En.MG using ( MG*Sq )

-- colored involutive yang–baxter operators

record YBOp* {ℓ ℓ'} {El : Type ℓ} (M* : MG*Sq El) (A : Type ℓ') : Type (ℓ-max ℓ ℓ') where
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
          (ap (x ▸_) (σ y z w)) (σ x z (y ▸ w)) (ap (z ▸_) (σ x y w))
    isGpd : isGroupoid C

SListYBAct : ∀ {ℓ} {A : Type ℓ} → YBAct A (SList A)
SListYBAct .YBAct._▸_ = _::_
SListYBAct .YBAct.σ = swap
SListYBAct .YBAct.σ² = swap²
SListYBAct .YBAct.yb = SList-hexagon
SListYBAct .YBAct.isGpd = is-groupoid

module YBActTheory {ℓ ℓ'} {A : Type ℓ} {C : Type ℓ'} (Act : YBAct A C) where

  open YBAct Act

  infixr 5 _⊳_

  _⊳_ : SList A → C → C
  xs ⊳ w =
    SListRec.rec w _▸_ σ σ² (λ x y z a → yb x y z a .Hexagon.⬡₌)
      (λ x y z a → yb x y z a .Hexagon.⬡₁) (λ x y z a → yb x y z a .Hexagon.⬡₂) isGpd xs

  σσ : (x y : A) (w : C) → σ x y w ∙ σ y x w ≡ refl
  σσ x y w = ap (σ x y w ∙_) (σ² y x w) ∙ rCancel (σ x y w)

  opaque
    σ⊳ : (x : A) (ys : SList A) (w : C) → x ▸ ys ⊳ w ≡ ys ⊳ (x ▸ w)
    σ⊳ x ys w =
      SListRecPaths.rec (λ ys → x ▸ ys ⊳ w) (λ ys → ys ⊳ (x ▸ w))
        refl
        (λ y {ys} p → σ x y (ys ⊳ w) ∙ ap (y ▸_) p)
        (λ y z {ys} p →
          let S i j = homotopyNaturalSq (σ y z) p j i
              T = invSquarev (compPath→Triangle₀ (sym (ap-∙ (y ▸_) (σ x z (ys ⊳ w)) (ap (z ▸_) p))))
              U = invSquareh (compPath→Triangle₀ (sym (ap-∙ (z ▸_) (σ x y (ys ⊳ w)) (ap (y ▸_) p))))
              V = T ∙h Hexagon→Square (yb x y z (ys ⊳ w))
              W = flipSquare (yaMorphSquare (S ∙v U))
              X' = V ∙v W
              Y = tpt3 (λ p' q r → Square p' (σ y z (ys ⊳ (x ▸ w))
                                             ∙ sym (ap (z ▸_) (σ x y (ys ⊳ w) ∙ ap (y ▸_) p))) q r)
                       (sym (lUnit _)) (sym (rUnit _)) (sym (rUnit _)) X'
          in flipSquare (yaaMorphSquare Y))
        isGpd
        ys

  opaque
    unfolding σ⊳

    σ⊳-nil : (x : A) (w : C) → σ⊳ x nil w ≡ refl
    σ⊳-nil x w = refl

    σ⊳-cons : (x z : A) (zs : SList A) (w : C)
      → σ⊳ x (z :: zs) w ≡ σ x z (zs ⊳ w) ∙ ap (z ▸_) (σ⊳ x zs w)
    σ⊳-cons x z zs w = refl

  σ⊳-nat : (x : A) (ys : SList A) {w w' : C} (p : w ≡ w')
    → Square (σ⊳ x ys w) (σ⊳ x ys w') (ap (λ v → x ▸ ys ⊳ v) p) (ap (λ v → ys ⊳ (x ▸ v)) p)
  σ⊳-nat x ys p i j = σ⊳ x ys (p i) j

  σ⊳-[] : (x y : A) (w : C) → σ⊳ x (y :: nil) w ≡ σ x y w
  σ⊳-[] x y w = σ⊳-cons x y nil w ∙ ap (λ q → σ x y w ∙ ap (y ▸_) q) (σ⊳-nil x w) ∙ sym (rUnit _)

  module _ (x y : A) (w : C) (z : A) (zs : SList A) where
    opaque
      private
        S : Square
            (σ z x (zs ⊳ (y ▸ w)))
            refl
            (ap (z ▸_) (σ⊳ x zs (y ▸ w)))
            (σ⊳ x (z :: zs) (y ▸ w))
        S = compPath→Square (sym (rUnit (ap (z ▸_) (σ⊳ x zs (y ▸ w))))
            ∙ lUnit (ap (z ▸_) (σ⊳ x zs (y ▸ w)))
            ∙ ap (_∙ ap (z ▸_) (σ⊳ x zs (y ▸ w))) (sym (σσ z x (zs ⊳ (y ▸ w))))
            ∙ sym (assoc (σ z x (zs ⊳ (y ▸ w))) (σ x z (zs ⊳ (y ▸ w))) (ap (z ▸_) (σ⊳ x zs (y ▸ w))))
            ∙ ap (σ z x (zs ⊳ (y ▸ w)) ∙_) (sym (σ⊳-cons x z zs (y ▸ w))))
        T : Square
            (σ z x (y ▸ zs ⊳ w))
            (σ z x (zs ⊳ (y ▸ w)))
            (ap (λ a → z ▸ x ▸ a) (σ⊳ y zs w))
            (ap (λ a → x ▸ z ▸ a) (σ⊳ y zs w))
        T = homotopyNaturalSq (σ z x) (σ⊳ y zs w)
        U : Square
            (ap (x ▸_) (σ z y (zs ⊳ w)))
            refl
            (ap (λ a → x ▸ z ▸ a) (σ⊳ y zs w))
            (ap (x ▸_) (σ⊳ y (z :: zs) w))
        U = compPath→Square (sym (rUnit (ap (λ a → x ▸ z ▸ a) (σ⊳ y zs w)))
            ∙ ap (ap (x ▸_)) (lUnit _
              ∙ ap (_∙ ap (z ▸_) (σ⊳ y zs w)) (sym (σσ z y (zs ⊳ w)))
              ∙ sym (assoc (σ z y (zs ⊳ w)) (σ y z (zs ⊳ w)) (ap (z ▸_) (σ⊳ y zs w)))
              ∙ ap (σ z y (zs ⊳ w) ∙_) (sym (σ⊳-cons y z zs w)))
            ∙ ap-∙ (x ▸_) (σ z y (zs ⊳ w)) (σ⊳ y (z :: zs) w))
        S' : Square
            (σ z y (zs ⊳ (x ▸ w)))
            refl
            (ap (z ▸_) (σ⊳ y zs (x ▸ w)))
            (σ⊳ y (z :: zs) (x ▸ w))
        S' = compPath→Square (sym (rUnit (ap (z ▸_) (σ⊳ y zs (x ▸ w))))
            ∙ lUnit (ap (z ▸_) (σ⊳ y zs (x ▸ w)))
            ∙ ap (_∙ ap (z ▸_) (σ⊳ y zs (x ▸ w))) (sym (σσ z y (zs ⊳ (x ▸ w))))
            ∙ sym (assoc (σ z y (zs ⊳ (x ▸ w))) (σ y z (zs ⊳ (x ▸ w))) (ap (z ▸_) (σ⊳ y zs (x ▸ w))))
            ∙ ap (σ z y (zs ⊳ (x ▸ w)) ∙_) (sym (σ⊳-cons y z zs (x ▸ w))))
        T' : Square
            (σ z y (x ▸ zs ⊳ w))
            (σ z y (zs ⊳ (x ▸ w)))
            (ap (λ a → z ▸ y ▸ a) (σ⊳ x zs w))
            (ap (λ a → y ▸ z ▸ a) (σ⊳ x zs w))
        T' = homotopyNaturalSq (σ z y) (σ⊳ x zs w)
        U' : Square
            (ap (y ▸_) (σ z x (zs ⊳ w)))
            refl
            (ap (λ a → y ▸ z ▸ a) (σ⊳ x zs w))
            (ap (y ▸_) (σ⊳ x (z :: zs) w))
        U' = compPath→Square (sym (rUnit (ap (λ a → y ▸ z ▸ a) (σ⊳ x zs w)))
            ∙ ap (ap (y ▸_)) (lUnit _
              ∙ ap (_∙ ap (z ▸_) (σ⊳ x zs w)) (sym (σσ z x (zs ⊳ w)))
              ∙ sym (assoc (σ z x (zs ⊳ w)) (σ x z (zs ⊳ w)) (ap (z ▸_) (σ⊳ x zs w)))
              ∙ ap (σ z x (zs ⊳ w) ∙_) (sym (σ⊳-cons x z zs w)))
            ∙ ap-∙ (y ▸_) (σ z x (zs ⊳ w)) (σ⊳ x (z :: zs) w))
        V : Hexagon (sym (ap (z ▸_) (σ x y (zs ⊳ w)))) (σ z x (y ▸ zs ⊳ w)) (ap (x ▸_) (σ z y (zs ⊳ w)))
              (σ z y (x ▸ zs ⊳ w)) (ap (y ▸_) (σ z x (zs ⊳ w))) (sym (σ x y (z ▸ zs ⊳ w)))
        V = HexagonRotate⁻ (yb z x y (zs ⊳ w))
        down : Square
               (σ z x (y ▸ zs ⊳ w) ∙ ap (x ▸_) (σ z y (zs ⊳ w)))
               (σ z y (x ▸ zs ⊳ w) ∙ ap (y ▸_) (σ z x (zs ⊳ w)))
               (ap (z ▸_) (σ x y (zs ⊳ w)))
               (σ x y (z ▸ zs ⊳ w))
        down = flipSquare (HexagonAssoc⁻ (Hexagon→Square V))
        left : Square
               (σ z x (y ▸ zs ⊳ w) ∙ ap (x ▸_) (σ z y (zs ⊳ w)))
               refl
               (ap (λ a → z ▸ x ▸ a) (σ⊳ y zs w) ∙ ap (z ▸_) (σ⊳ x zs (y ▸ w)))
               (ap (x ▸_) (σ⊳ y (z :: zs) w) ∙ σ⊳ x (z :: zs) (y ▸ w))
        left = tpt (λ a → Square
                      (σ z x (y ▸ zs ⊳ w) ∙ ap (x ▸_) (σ z y (zs ⊳ w)))
                      a
                      (ap (λ a → z ▸ x ▸ a) (σ⊳ y zs w) ∙ ap (z ▸_) (σ⊳ x zs (y ▸ w)))
                      (ap (x ▸_) (σ⊳ y (z :: zs) w) ∙ σ⊳ x (z :: zs) (y ▸ w)))
                   (sym (lUnit refl))
                   ((T ∙v S) ∙h (U ∙v (λ i j → σ⊳ x (z :: zs) (y ▸ w) i)))
        right : Square
                (σ z y (x ▸ zs ⊳ w) ∙ ap (y ▸_) (σ z x (zs ⊳ w)))
                refl
                (ap (λ a → z ▸ y ▸ a) (σ⊳ x zs w) ∙ ap (z ▸_) (σ⊳ y zs (x ▸ w)))
                (ap (y ▸_) (σ⊳ x (z :: zs) w) ∙ σ⊳ y (z :: zs) (x ▸ w))
        right = tpt (λ a → Square
                       (σ z y (x ▸ zs ⊳ w) ∙ ap (y ▸_) (σ z x (zs ⊳ w)))
                       a
                       (ap (λ a → z ▸ y ▸ a) (σ⊳ x zs w) ∙ ap (z ▸_) (σ⊳ y zs (x ▸ w)))
                       (ap (y ▸_) (σ⊳ x (z :: zs) w) ∙ σ⊳ y (z :: zs) (x ▸ w)))
                    (sym (lUnit refl))
                    ((T' ∙v S') ∙h (U' ∙v (λ i j → σ⊳ y (z :: zs) (x ▸ w) i)))

      yb⊳-step : (p : (ap (x ▸_) (σ⊳ y zs w) ∙∙ σ⊳ x zs (y ▸ w) ∙∙ ap (zs ⊳_) (σ x y w))
            ≡ (σ x y (zs ⊳ w) ∙∙ ap (y ▸_) (σ⊳ x zs w) ∙∙ σ⊳ y zs (x ▸ w)))
        → Square
          (ap (x ▸_) (σ⊳ y (z :: zs) w) ∙ σ⊳ x (z :: zs) (y ▸ w))
          (ap (y ▸_) (σ⊳ x (z :: zs) w) ∙ σ⊳ y (z :: zs) (x ▸ w))
          (σ x y (z ▸ zs ⊳ w))
          (ap ((z :: zs) ⊳_) (σ x y w))
      yb⊳-step p i j =
        let P = sym (ap-∙∙ (z ▸_) (ap (x ▸_) (σ⊳ y zs w)) (σ⊳ x zs (y ▸ w)) (ap (zs ⊳_) (σ x y w)))
              ∙ ap (ap (z ▸_)) p
              ∙ ap-∙∙ (z ▸_) (σ x y (zs ⊳ w)) (ap (y ▸_) (σ⊳ x zs w)) (σ⊳ y zs (x ▸ w))
        in hcomp (λ k → λ
              { (i = i0) → left j k
              ; (i = i1) → right j k
              ; (j = i0) → down i k
              ; (j = i1) → ap ((z :: zs) ⊳_) (σ x y w) i
              })
            (compPath→Square (lUnit _ ∙ Square→compPath (doubleCompPathEq→compPathEq P) ∙ sym (rUnit _) ∙ assoc _ _ _) i j)

  opaque
    yb⊳∙∙ : (x y : A) (ys : SList A) (w : C)
      → (ap (x ▸_) (σ⊳ y ys w) ∙∙ σ⊳ x ys (y ▸ w) ∙∙ ap (ys ⊳_) (σ x y w))
      ≡ (σ x y (ys ⊳ w) ∙∙ ap (y ▸_) (σ⊳ x ys w) ∙∙ σ⊳ y ys (x ▸ w))
    yb⊳∙∙ x y ys w = SListRec2Paths.rec
      (λ ys → x ▸ y ▸ ys ⊳ w)
      (λ ys → ys ⊳ (y ▸ x ▸ w))
      (λ ys → ap (x ▸_) (σ⊳ y ys w) ∙∙ σ⊳ x ys (y ▸ w) ∙∙ ap (ys ⊳_) (σ x y w))
      (λ ys → σ x y (ys ⊳ w) ∙∙ ap (y ▸_) (σ⊳ x ys w) ∙∙ σ⊳ y ys (x ▸ w))
      ((λ i → ap (x ▸_) (σ⊳-nil y w i) ∙∙ σ⊳-nil x (y ▸ w) i ∙∙ σ x y w)
      ∙ sym (lUnit (σ x y w))
      ∙ rUnit _ ∙ rUnit _
      ∙ sym (assoc (σ x y w) refl refl)
      ∙ sym (doubleCompPath≡compPath (σ x y w) refl refl)
      ∙ (λ i → σ x y w ∙∙ ap (y ▸_) (σ⊳-nil x w (~ i)) ∙∙ σ⊳-nil y (x ▸ w) (~ i)))
      (λ z {zs} p →
        doubleCompPath≡compPath (ap (x ▸_) (σ⊳ y (z :: zs) w)) (σ⊳ x (z :: zs) (y ▸ w)) (ap ((z :: zs) ⊳_) (σ x y w))
        ∙ assoc (ap (x ▸_) (σ⊳ y (z :: zs) w)) (σ⊳ x (z :: zs) (y ▸ w)) (ap ((z :: zs) ⊳_) (σ x y w))
        ∙ sym (Square→compPath (yb⊳-step x y w z zs p))
        ∙ sym (doubleCompPath≡compPath (σ x y (z ▸ zs ⊳ w)) (ap (y ▸_) (σ⊳ x (z :: zs) w)) (σ⊳ y (z :: zs) (x ▸ w))))
      isGpd
      ys

  yb⊳ : (x y : A) (ys : SList A) (w : C)
    → Hexagon (ap (x ▸_) (σ⊳ y ys w)) (σ⊳ x ys (y ▸ w)) (ap (ys ⊳_) (σ x y w))
        (σ x y (ys ⊳ w)) (ap (y ▸_) (σ⊳ x ys w)) (σ⊳ y ys (x ▸ w))
  yb⊳ x y ys w = doubleCompPath→Hexagon (yb⊳∙∙ x y ys w)

open YBActTheory public
