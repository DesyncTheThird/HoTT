module En.Prelude.Base where

open import Cubical.Foundations.Prelude
  renaming ( congS to ap
           ; cong to apd
           ; congP to apP
           ; subst to tpt
           ; _∙₂_ to _∙h_
           ) public
open import Cubical.Foundations.HLevels public
open import Cubical.Foundations.Path public
open import Cubical.Foundations.GroupoidLaws
  renaming ( cong-∙ to ap-∙
           ; cong-∙∙ to ap-∙∙
           ; symDistr to sym-∙
           ) public
open import Cubical.Foundations.Function public
open import Cubical.Foundations.Equiv public
open import Cubical.Foundations.Structure public
open import Cubical.Foundations.Isomorphism public
open import Cubical.Foundations.Function public
open import Cubical.Data.Sigma public
open import Cubical.Data.Nat hiding ( elim ) public
open import Cubical.Data.Nat.Properties public
import Cubical.Data.SumFin
import Cubical.Data.Fin
-- finite types as iterated sums
module FS = Cubical.Data.SumFin hiding ( elim ; ⊤ ; tt ; _⊎_ ; inl ; inr )
-- finite types as bounded naturals
module FN = Cubical.Data.Fin hiding ( elim ; _/_ )
open import Cubical.Relation.Nullary.Base public
open import Cubical.Data.Nat.Order public
open import Cubical.Data.Empty hiding ( elim ; rec ) public
open import Cubical.Data.Nat.Order.Inductive public
open import Cubical.Data.Nat.Order public
open import Cubical.Relation.Binary public

-- universe levels
variable
  ℓ ℓ' ℓ'' ℓ''' : Level

-- doubleCompPath equational reasoning that shows all points
∙∙-syntax : ∀ {ℓ} {A : Type ℓ} (x y z w : A) → x ≡ y → y ≡ z → z ≡ w → x ≡ w
∙∙-syntax _ _ _ _ p q r = p ∙∙ q ∙∙ r
{-# INLINE ∙∙-syntax #-}

infixr 2.5 ∙∙-syntax
syntax ∙∙-syntax x y z w p q r = x ≡⟨ p ⟩∙∙ y ≡⟨ q ⟩∙∙ z ≡⟨ r ⟩∙∙ w ∎∙∙

infix 15 _≅_
_≅_ = Iso

-- forward and backward maps of an equivalence
–> : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} → A ≃ B → A → B
–> = equivFun

<– : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} → A ≃ B → B → A
<– = invEq

-- inverse of an equivalence
infix 40 _⁻¹ₑ
_⁻¹ₑ : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} → A ≃ B → B ≃ A
_⁻¹ₑ = invEquiv

-- shortcut for isoToEquiv
isoEquiv : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B) (g : B → A)
  → section f g × retract f g → A ≃ B
isoEquiv f g (sec , ret) = isoToEquiv (iso f g sec ret)

postulate
    sorry : ∀ {ℓ : Level} {A : Type ℓ} → A
