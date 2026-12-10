module En.SList.1Cells where

open import En.Prelude
open import En.SList.0Cells
open import En.SList.Base
open import En.YB.Base
open import En.YB.Properties using ( module Properties )
open import En.YB.Swap using ( module Swap )
open import En.YB.Braid using ( module Braid )
import En.SMG as S hiding (SMG* ; SMG*Fun)

private
  variable
    A : Type ℓ

  module SL {ℓ} {A : Type ℓ} where
    open Properties (SListYBAct {A = A}) public
    open Swap (SListYBAct {A = A}) public
    open Braid (SListYBAct {A = A}) public

open SL

++-Λ : (xs : SList A) → nil ++ xs ≡ xs
++-Λ xs = refl

++-ρ : (xs : SList A) → xs ++ nil ≡ xs
++-ρ = SListRecPaths.rec (_++ nil) (λ xs → xs) refl (λ x → ap (x ::_)) (λ x y → homotopyNaturalSq (swap x y)) is-groupoid

opaque
  ++-α : (xs ys zs : SList A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-α = ⊳-++

++-:: : (x : A) (xs ys : SList A) → (x :: xs) ++ ys ≡ xs ++ (x :: ys)
++-:: = σ⊳

++-::-nil : (x : A) (ys : SList A) → ++-:: x nil ys ≡ refl
++-::-nil = σ⊳-nil

++-::-cons : (x z : A) (zs ys : SList A)
  → ++-:: x (z :: zs) ys ≡ σ⊳∷ x z (++-:: x zs ys)
++-::-cons = σ⊳-cons

swap²-++-:: : (x y : A) (xs ys : SList A) → swap x y (xs ++ ys) ∙ swap y x (xs ++ ys) ≡ refl
swap²-++-:: x y xs ys = σσ x y (xs ++ ys)

++-β : (xs ys : SList A) → xs ++ ys ≡ ys ++ xs
++-β xs ys =
  SListRecPaths.rec (_++ ys) (ys ++_)
    (sym (++-ρ ys))
    (λ x {xs} → β⊳∷ x ys)
    (λ x y {xs} → β⊳-swap x y ys)
    is-groupoid
    xs
