module En.SList.1Cells where

open import En.Prelude
open import En.SList.0Cells
open import En.SList.Base
import En.SMG as S hiding (SMG* ; SMG*Fun)

private
  variable
    A : Type ℓ

++-Λ : (xs : SList A) → nil ++ xs ≡ xs
++-Λ xs = refl

++-ρ : (xs : SList A) → xs ++ nil ≡ xs
++-ρ =
  SListElimSet.elim
    (λ xs → xs ++ nil ≡ xs)
    refl
    (λ x → ap (x ::_))
    (λ x y p → homotopyNaturalSq (swap x y) p)
    (λ xs → is-groupoid (xs ++ nil) xs)

opaque
  ++-α : (xs ys zs : SList A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-α xs ys zs =
    SListElimSet.elim (λ xs → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs))
      refl
      (λ x → ap (x ::_))
      (λ x y p → homotopyNaturalSq (swap x y) p)
      (λ xs → is-groupoid ((xs ++ ys) ++ zs) (xs ++ ys ++ zs)) xs

opaque
  ++-:: : (x : A) (xs ys : SList A) → (x :: xs) ++ ys ≡ xs ++ (x :: ys)
  ++-:: x xs ys =
    SListElimPaths.elim (λ _ → SList _) (λ xs → (x :: xs) ++ ys) (λ xs → xs ++ (x :: ys))
      refl
      (λ y {xs} p → swap x y (xs ++ ys) ∙ ap (y ::_) p)
      (λ y z {xs} p →
        let S = homotopyNaturalSq (swap y z) p
            T = □-symⱼ (△∙→△₀₀₂₁ (sym (ap-∙ (y ::_) (swap x z (xs ++ ys)) (ap (z ::_) p))))
            U = □-symᵢ (△∙→△₀₀₂₁ (sym (ap-∙ (z ::_) (swap x y (xs ++ ys)) (ap (y ::_) p))))
            V = T □∙₁□ SList-⬡ x y z (xs ++ ys)
            W = ⬭₀₁₁₀→⬭ (□→□₁₃₂₁ (S □∙₂□ U))
            Y = □≡ (sym (lUnit _)) refl W refl V
        in ⬡₀₄₃₁→⬡₅₁₂₄ Y)
      (λ xs → is-groupoid)
      xs

opaque
  unfolding ++-::
  ++-::-nil : (x : A) (ys : SList A) → ++-:: x nil ys ≡ refl
  ++-::-nil x ys = refl

  ++-::-cons : (x z : A) (zs ys : SList A)
    → ++-:: x (z :: zs) ys ≡ swap x z (zs ++ ys) ∙ ap (z ::_) (++-:: x zs ys)
  ++-::-cons x z zs ys = refl

module _ (x y : A) (xs ys : SList A) (z : A) (zs : SList A) where
  opaque
    private
      S : Square
          (ap (z ::_) (++-:: x zs (y :: xs)))
          (++-:: x (z :: zs) (y :: xs))
          (swap z x (zs ++ y :: xs))
          refl
      S = □≡ refl refl (sym (++-::-cons x z zs (y :: xs))) (ap sym (swap² x z _))
          (∙-fill₀₂₂₁ (swap x z _) (ap (z ::_) (++-:: x zs (y :: xs))))
      T : Square
          (ap (λ a → z :: x :: a) (++-:: y zs xs))
          (ap (λ a → x :: z :: a) (++-:: y zs xs))
          (swap z x (y :: zs ++ xs))
          (swap z x (zs ++ y :: xs))
      T = homotopyNaturalSq (swap z x) (++-:: y zs xs)
      U : Square
          (ap (λ a → x :: z :: a) (++-:: y zs xs))
          (ap (x ::_) (++-:: y (z :: zs) xs))
          (ap (x ::_) (swap z y (zs ++ xs)))
          refl
      U = □≡ refl refl (ap (ap (x ::_)) (sym (++-::-cons y z zs xs))) (ap (ap (x ::_) ∘ sym) (swap² y z _))
          (λ i j → x :: ∙-fill₀₂₂₁ (swap y z _) (ap (z ::_) (++-:: y zs xs)) i j)
      S' : Square
          (ap (z ::_) (++-:: y zs (x :: xs)))
          (++-:: y (z :: zs) (x :: xs))
          (swap z y (zs ++ x :: xs))
          refl
      S' = □≡ refl refl (sym (++-::-cons y z zs (x :: xs))) (ap sym (swap² y z _))
          (∙-fill₀₂₂₁ (swap y z _) (ap (z ::_) (++-:: y zs (x :: xs))))
      T' : Square
          (ap (λ a → z :: y :: a) (++-:: x zs xs))
          (ap (λ a → y :: z :: a) (++-:: x zs xs))
          (swap z y (x :: zs ++ xs))
          (swap z y (zs ++ x :: xs))
      T' = homotopyNaturalSq (swap z y) (++-:: x zs xs)
      U' : Square
          (ap (λ a → y :: z :: a) (++-:: x zs xs))
          (ap (y ::_) (++-:: x (z :: zs) xs))
          (ap (y ::_) (swap z x (zs ++ xs)))
          refl
      U' = □≡ refl refl (ap (ap (y ::_)) (sym (++-::-cons x z zs xs))) (ap (ap (y ::_) ∘ sym) (swap² x z _))
          (λ i j → y :: ∙-fill₀₂₂₁ (swap x z _) (ap (z ::_) (++-:: x zs xs)) i j)
      V : Hexagon∙ (sym (ap (z ::_) (swap x y (zs ++ xs)))) (swap z x (y :: zs ++ xs)) (ap (x ::_) (swap z y (zs ++ xs))) (sym (swap x y (z :: zs ++ xs))) (ap (y ::_) (swap z x (zs ++ xs))) (swap z y (x :: zs ++ xs))
      V = ⬡∙→⬡∙₅₀₁₂₃₄ (⬡→⬡∙ (hexagon (⬡₌ z x y (zs ++ xs)) (⬡₁ z x y (zs ++ xs)) (⬡₂ z x y (zs ++ xs))))
      down : Square
             (ap (z ::_) (swap x y (zs ++ xs)))
             (swap x y (z :: zs ++ xs))
             (swap z x (y :: zs ++ xs) ∙ ap (x ::_) (swap z y (zs ++ xs)))
             (swap z y (x :: zs ++ xs) ∙ ap (y ::_) (swap z x (zs ++ xs)))
      down = □-symⱼ (⬡∙→⬡₀₁₃₄ V)
      left : Square
             (ap (λ a → z :: x :: a) (++-:: y zs xs) ∙ ap (z ::_) (++-:: x zs (y :: xs)))
             (ap (x ::_) (++-:: y (z :: zs) xs) ∙ ++-:: x (z :: zs) (y :: xs))
             (swap z x (y :: zs ++ xs) ∙ ap (x ::_) (swap z y (zs ++ xs)))
             refl
      left = ((T □∙₂□ U) □∙₁⬭ sym (rUnit _)) □∙₁□ S
      right : Square
              (ap (λ a → z :: y :: a) (++-:: x zs xs) ∙ ap (z ::_) (++-:: y zs (x :: xs)))
              (ap (y ::_) (++-:: x (z :: zs) xs) ∙ ++-:: y (z :: zs) (x :: xs))
              (swap z y (x :: zs ++ xs) ∙ ap (y ::_) (swap z x (zs ++ xs)))
              refl
      right = ((T' □∙₂□ U') □∙₁⬭ sym (rUnit _)) □∙₁□ S'


    E : (p : ((λ i → x :: ++-:: y zs xs i) ∙∙ ++-:: x zs (y :: xs) ∙∙ (λ i → zs ++ swap x y xs i))
          ≡ (swap x y (zs ++ xs) ∙∙ (λ i → y :: ++-:: x zs xs i) ∙∙ ++-:: y zs (x :: xs)))
      → Square
        (ap (x ::_) (++-:: y (z :: zs) xs) ∙ ++-:: x (z :: zs) (y :: xs))
        (ap (y ::_) (++-:: x (z :: zs) xs) ∙ ++-:: y (z :: zs) (x :: xs))
        (swap x y (z :: zs ++ xs))
        (ap (z :: zs ++_) (swap x y xs))

    E p i j =
      let P = sym (ap-∙∙ (z ::_) ((λ i → x :: ++-:: y zs xs i)) (++-:: x zs (y :: xs)) (ap (zs ++_) (swap x y xs)))
            ∙ ap (ap (z ::_)) p
            ∙ ap-∙∙ (z ::_) (swap x y (zs ++ xs)) (ap (y ::_) (++-:: x zs xs)) (++-:: y zs (x :: xs))
      in □-slide (□worm left (λ _ → ap (z :: zs ++_) (swap x y xs)) right down)
           (⬡∙∙→⬡₀₂₃₅ P) i j

module _ (x y : A) (xs ys : SList A) (z : A) (zs : SList A) (p : xs ++ ys ≡ ys ++ xs) where
  opaque
    ++-β-aux : (ap (x ::_) (++-:: y ys xs) ∙∙ ++-:: x ys (y :: xs) ∙∙ ap (ys ++_) (swap x y xs))
      ≡ (swap x y (ys ++ xs) ∙∙ ap (y ::_) (++-:: x ys xs) ∙∙ ++-:: y ys (x :: xs))
    ++-β-aux = SListElim2Paths.elim
      (λ _ → SList A)
      (λ ys → x :: y :: ys ++ xs)
      (λ ys → ys ++ y :: x :: xs)
      (λ ys → (ap (_::_ x) (++-:: y ys xs) ∙∙ ++-:: x ys (y :: xs) ∙∙
             ap (_++_ ys) (swap x y xs)))
      (λ ys → (swap x y (ys ++ xs) ∙∙ ap (_::_ y) (++-:: x ys xs) ∙∙
            ++-:: y ys (x :: xs)))
      ((λ i → ap (x ::_) (++-::-nil y xs i) ∙∙ ++-::-nil x (y :: xs) i ∙∙ ap (nil ++_) (swap x y xs))
      ∙ (
        refl ∙ (swap x y (nil ++ xs))
          ≡⟨ sym (lUnit (swap x y (nil ++ xs))) ⟩
        (swap x y (nil ++ xs))
          ≡⟨ (rUnit _ ∙ rUnit _)⟩
        (swap x y (nil ++ xs) ∙ refl) ∙ refl
          ≡⟨ sym (assoc (swap x y (nil ++ xs)) refl refl) ⟩
        (swap x y (nil ++ xs) ∙ refl ∙ refl)
          ≡⟨ sym (doubleCompPath≡compPath (swap x y (nil ++ xs)) refl refl) ⟩
        (swap x y (nil ++ xs) ∙∙ refl ∙∙ refl)
        ∎
      )
      ∙ (λ i → swap x y (nil ++ xs) ∙∙ ap (y ::_) (++-::-nil x xs (~ i)) ∙∙ ++-::-nil y (x :: xs) (~ i)))
      (λ z {zs} p → ⬡∙→⬡∙∙ (⬡₀₂₃₅→⬡∙ (E x y xs ys z zs p)))
      (λ _ → is-groupoid)
      ys

  opaque
    β-ap-∙₁ : ap (x ::_) (ap (y ::_) p ∙ ++-:: y ys xs)
      ≡ ap (x ::_) (ap (y ::_) p) ∙ ap (x ::_) (++-:: y ys xs)
    β-ap-∙₁ = ap-∙ (x ::_) (ap (y ::_) p) (++-:: y ys xs)

    β-ap-∙₂ : ap (y ::_) (ap (x ::_) p) ∙ ap (y ::_) (++-:: x ys xs)
      ≡ ap (y ::_) (ap (x ::_) p ∙ ++-:: x ys xs)
    β-ap-∙₂ = sym (ap-∙ (y ::_) (ap (x ::_) p) (++-:: x ys xs))

    β-swap :
      PathP (λ i → swap x y xs i ++ ys ≡ ys ++ swap x y xs i)
        (ap (x ::_) (ap (y ::_) p ∙ ++-:: y ys xs) ∙ ++-:: x ys (y :: xs))
        (ap (y ::_) (ap (x ::_) p ∙ ++-:: x ys xs) ∙ ++-:: y ys (x :: xs))
    β-swap =
      □≡ (assoc _ _ _ ∙ ap (_∙ ++-:: x ys (y :: xs)) (sym β-ap-∙₁)) refl
         (assoc _ _ _ ∙ ap (_∙ ++-:: y ys (x :: xs)) β-ap-∙₂) refl
         (homotopyNaturalSq (swap x y) p □∙₁□ ⬡∙∙→⬡₀₂₃₅ ++-β-aux)

++-β : (xs ys : SList A) → xs ++ ys ≡ ys ++ xs
++-β xs ys =
  SListElimPaths.elim (λ _ → SList _) (_++ ys) (ys ++_)
    (sym (++-ρ ys))
    (λ x {xs} p → ap (x ::_) p ∙ ++-:: x ys xs)
    (λ x y {xs} p → β-swap x y xs ys x ys p)
    (λ _ → is-groupoid)
    xs
