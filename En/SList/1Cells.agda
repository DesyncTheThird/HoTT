module En.SList.1Cells where

open import En.Prelude
open import En.SList.0Cells
open import En.SList.Base
open import En.YB.Base
open import En.YB.Properties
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

++-:: : (x : A) (xs ys : SList A) → (x :: xs) ++ ys ≡ xs ++ (x :: ys)
++-:: = σ⊳ SListYBAct

++-::-nil : (x : A) (ys : SList A) → ++-:: x nil ys ≡ refl
++-::-nil = σ⊳-nil SListYBAct

++-::-cons : (x z : A) (zs ys : SList A)
  → ++-:: x (z :: zs) ys ≡ swap x z (zs ++ ys) ∙ ap (z ::_) (++-:: x zs ys)
++-::-cons = σ⊳-cons SListYBAct

swap²-++-:: : (x y : A) (xs ys : SList A) → swap x y (xs ++ ys) ∙ swap y x (xs ++ ys) ≡ refl
swap²-++-:: x y xs ys = σσ SListYBAct x y (xs ++ ys)

-- this is the generalised path algebra used in β-boundary
-- if inlined it causes agda to run out of memory

β-chain : {X : Type ℓ} {a a' b c d e f g : X}
  {A : a ≡ b} {B : b ≡ c} {C : c ≡ d} {D : d ≡ e} {E : b ≡ f} {F : f ≡ g} {G : g ≡ e}
  {S : a ≡ a'} {T : a' ≡ f}
  → B ∙ C ∙ D ≡ E ∙ F ∙ G
  → A ∙ E ≡ S ∙ T
  → ((A ∙ B) ∙ C) ∙ D ≡ S ∙ ((T ∙ F) ∙ G)
β-chain {A = A} {B} {C} {D} {E} {F} {G} {S} {T} H N =
  ((A ∙ B) ∙ C) ∙ D
    ≡⟨ sym (assoc (A ∙ B) C D) ⟩
  (A ∙ B) ∙ (C ∙ D)
    ≡⟨ sym (assoc A B (C ∙ D)) ⟩
  A ∙ (B ∙ (C ∙ D))
    ≡⟨ ap (A ∙_) H ⟩
  A ∙ (E ∙ (F ∙ G))
    ≡⟨ assoc A E (F ∙ G) ⟩
  (A ∙ E) ∙ (F ∙ G)
    ≡⟨ ap (_∙ F ∙ G) N ⟩
  (S ∙ T) ∙ (F ∙ G)
    ≡⟨ sym (assoc S T (F ∙ G)) ⟩
  S ∙ (T ∙ (F ∙ G))
    ≡⟨ ap (S ∙_) (assoc T F G) ⟩
  S ∙ ((T ∙ F) ∙ G) ∎

module _ (x y : A) (xs ys : SList A) (z : A) (zs : SList A) (p : xs ++ ys ≡ ys ++ xs) where
  opaque
    ++-β-aux : (ap (x ::_) (++-:: y ys xs) ∙∙ ++-:: x ys (y :: xs) ∙∙ ap (ys ++_) (swap x y xs))
      ≡ (swap x y (ys ++ xs) ∙∙ ap (y ::_) (++-:: x ys xs) ∙∙ ++-:: y ys (x :: xs))
    ++-β-aux = yb⊳∙∙ SListYBAct x y ys xs

  opaque
    β-ap-∙₁ : ap (x ::_) (ap (y ::_) p ∙ ++-:: y ys xs)
      ≡ ap (x ::_) (ap (y ::_) p) ∙ ap (x ::_) (++-:: y ys xs)
    β-ap-∙₁ = ap-∙ (x ::_) (ap (y ::_) p) (++-:: y ys xs)

    β-aux' : ap (x ::_) (++-:: y ys xs) ∙ ++-:: x ys (y :: xs) ∙ ap (ys ++_) (swap x y xs)
      ≡ swap x y (ys ++ xs) ∙ ap (y ::_) (++-:: x ys xs) ∙ ++-:: y ys (x :: xs)
    β-aux' = Hexagon∙∙→Hexagon∙ ++-β-aux

    β-nat : ap (x ::_) (ap (y ::_) p) ∙ swap x y (ys ++ xs)
      ≡ swap x y (xs ++ ys) ∙ ap (y ::_) (ap (x ::_) p)
    β-nat = sym (homotopyNatural (swap x y) p)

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
  SListRecPaths.rec (_++ ys) (ys ++_)
    (sym (++-ρ ys))
    (λ x {xs} p → ap (x ::_) p ∙ ++-:: x ys xs)
    (λ x y {xs} p → β-swap x y xs ys x ys p)
    is-groupoid
    xs
