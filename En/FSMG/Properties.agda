module En.FSMG.Properties where

open import En.Prelude
open import En.FSMG.Base
import En.SMG as S hiding (SMG* ; SMG*Fun)
open import En.SMG.Free
open import Cubical.HITs.Truncation as Trunc

FSMG* : ∀ {ℓ} (A : Type ℓ) → S.SMG*Sq (FSMG A)
FSMG* A .S.𝕀 = 𝕀
FSMG* A .S._⊗_ = _⊗_
FSMG* A .S.α = α
FSMG* A .S.Λ = Λ
FSMG* A .S.ρ = ρ
FSMG* A .S.β = β
FSMG* A .S.▽ = ▽
FSMG* A .S.⬠₌ = ⬠₌
FSMG* A .S.⬠₁ = ⬠₁
FSMG* A .S.⬠₂ = ⬠₂
FSMG* A .S.⬡₌ = ⬡₌
FSMG* A .S.⬡₁ = ⬡₁
FSMG* A .S.⬡₂ = ⬡₂
FSMG* A .S.β² = β²
FSMG* A .S.is-groupoid = is-groupoid

module Univ {ℓ₁ ℓ₂} (A : Type ℓ₁) (B : Type ℓ₂) (B* : S.SMG*Sq B) where

  module B = S.SMG*Sq B*

  module _ (f : A → B) where

    module Rec = FSMG*Rec A f B.𝕀 B._⊗_ B.α B.Λ B.ρ B.β
                          B.▽ B.⬠₌ B.⬠₁ B.⬠₂ B.⬡₌ B.⬡₁ B.⬡₂ B.β² B.is-groupoid

    _♯ : FSMG A → B
    _♯ = Rec.rec

    _♯* : S.SMG*Fun*Sq (FSMG* A) B* _♯
    _♯* .S.-𝕀 = refl
    _♯* .S.-⊗ X Y = refl
    _♯* .S.-α₌ X Y Z = ap _♯ (α X Y Z) -- B.α (X ♯) (Y ♯) (Z ♯)
    _♯* .S.-α₁ X Y Z i j = (ap _♯ (α X Y Z)) j
    _♯* .S.-α₂ X Y Z i j = (B.α (X ♯) (Y ♯) (Z ♯)) j
    _♯* .S.-Λ X = △∙→△₀₂₂₁ (rCancel (B.Λ (X ♯)))
    _♯* .S.-ρ X = △∙→△₀₂₂₁ (rCancel (B.ρ (X ♯)))
    _♯* .S.-β X Y i j = (B.β (X ♯) (Y ♯)) i

  _♭ : Σ (FSMG A → B) (S.SMG*Fun*Sq (FSMG* A) B*) → (A → B)
  _♭ (g , _) = g ∘ η

  ♯-uniq : (f : A → B) (h : FSMG A → B) (h* : S.SMG*Fun*Sq (FSMG* A) B* h) → (h ∘ η ≡ f) → ∀ xs → h xs ≡ (f ♯) xs

  ♯-uniq f h h* p = let open S in
    FSMG*Elim*Set.elim A
      (λ a → ap (_$ a) p)
      (h* .-𝕀)
      (λ {X = X} {Y = Y} p q → h* .-⊗ X Y ∙ ap₂ B._⊗_ p q) -- h* .-⊗ X Y ∙ ap (B._⊗ h Y) p  ∙ ap ((f ♯) X B.⊗_) q)
      (λ {X = X} {Y = Y} {Z = Z} p q r →
        □≡ (sym (assoc _ _ _) ∙ ap (h* .-⊗ (X FSMG.⊗ Y) Z ∙_)
              (sym (ap₂-∙ B._⊗_ (h* .-⊗ X Y) (ap₂ B._⊗_ p q) refl r) ∙ ap (ap₂ B._⊗_ _) (sym (lUnit r))))
           refl
           (sym (assoc _ _ _) ∙ ap (h* .-⊗ X (Y FSMG.⊗ Z) ∙_)
              (sym (ap₂-∙ B._⊗_ refl p (h* .-⊗ Y Z) (ap₂ B._⊗_ q r)) ∙ ap (λ x → ap₂ B._⊗_ x _) (sym (lUnit p))))
           refl
           (flipSquare ((h* .-α₁ X Y Z □∙₂□ h* .-α₂ X Y Z) □∙₂□ B.α-nat p q r)))
      (λ {X = X} p →
        let R : Square (h* .-⊗ FSMG.𝕀 X) (sym (B.Λ (h X))) (ap h (FSMG.Λ X)) (ap (B._⊗ h X) (h* .-𝕀))
            R = h* .-Λ X
            S : Square (sym (B.Λ (h X))) (sym (B.Λ ((f ♯) X))) p (ap (B.𝕀 B.⊗_) p)
            S = □-symⱼ (S.Λ-nat*sq' B* p)
            V : Square (h* .-⊗ FSMG.𝕀 X) (sym (B.Λ ((f ♯) X))) (ap h (FSMG.Λ X) ∙ p) (ap (B._⊗ (h X)) (h* .-𝕀) ∙ ap (B.𝕀 B.⊗_) p)
            V = R □∙₂□ S
            in ⬡∙→⬡₀₃₄₅ (⬡₀₁₃₄→⬡∙ V)
               □∙₀⬭ ap (h* .-⊗ FSMG.𝕀 X ∙_) (sym (Square→compPath (ap₂-coh₁ B._⊗_ (h* .-𝕀) p)) ∙ sym (rUnit _))
               )
      (λ {X = X} q i j →
        let left1 : Square (refl {x = h X B.⊗ h FSMG.𝕀})
                           (h* .-⊗ X FSMG.𝕀)
                           (sym (h* .-⊗ X FSMG.𝕀))
                           (refl {x = h X B.⊗ h FSMG.𝕀})
            left1 i j = (h* .-⊗ X FSMG.𝕀) (~ i ∨ j)
            left2 : Square (ap (B._⊗ h FSMG.𝕀) q)
                           (ap₂ B._⊗_ q (h* .-𝕀))
                           (refl {x = h X B.⊗ h FSMG.𝕀})
                           (ap ((f ♯) X B.⊗_) (h* .-𝕀))
            left2 i j = B._⊗_ (q j) (h* .-𝕀 (i ∧ j))
            left : Square (ap (B._⊗ h FSMG.𝕀) q)
                          (h* .-⊗ X FSMG.𝕀 ∙ ap₂ B._⊗_ q (h* .-𝕀))
                          (sym (h* .-⊗ X FSMG.𝕀))
                          (ap ((f ♯) X B.⊗_) (h* .-𝕀))
            left = (left1 □∙₁□ left2) □∙₀⬭ sym (lUnit _)
            right : Square q q refl refl
            right i = q
            up : Square (ap ((f ♯) X B.⊗_) (h* .-𝕀) ∙ B.ρ ((f ♯) X))
                        (B.ρ ((f ♯) X))
                        (ap ((f ♯) X B.⊗_) (h* .-𝕀))
                        (refl {x = (f ♯) X})
            up = △∙→△₀₂₂₁ refl
            down' : Square (sym (h* .-⊗ X FSMG.𝕀))
                          (B.ρ (h X))
                          (ap (h X B.⊗_) (h* .-𝕀))
                          (ap h (FSMG.ρ X))
            down' i j = h* .-ρ X i (~ j)
            down : Square (sym (h* .-⊗ X FSMG.𝕀))
                          (refl {x = h X})
                          (ap (h X B.⊗_) (h* .-𝕀) ∙ B.ρ (h X))
                          (ap h (FSMG.ρ X))
            down = □→□₀₁₂₂ down'
            base1 : Square (ap (B._⊗ h FSMG.𝕀) q)
                           (ap (B._⊗ B.𝕀) q)
                           (ap ((h X) B.⊗_) (h* .-𝕀))
                           (ap ((f ♯) X B.⊗_) (h* .-𝕀))
            base1 = ⊗-bi B* q (h* .-𝕀)
            base2 : Square (ap (B._⊗ B.𝕀) q)
                           q
                           (B.ρ (h X))
                           (B.ρ ((f ♯) X))
            base2 = ρ-nat*sq B* q
            base : Square (ap (B._⊗ (h FSMG.𝕀)) q)
                          q
                          (ap (h X B.⊗_) (h* .-𝕀) ∙ B.ρ (h X))
                          (ap ((f ♯) X B.⊗_) (h* .-𝕀) ∙ B.ρ ((f ♯) X))
            base = base1 □∙₂□ base2
            in □-slide (□worm left up right (flipSquare down)) base i j
            )
          (λ {X = X} {Y} q q' →
              let P : Square (h* .-⊗ X Y)
                             (h* .-⊗ Y X)
                             (ap h (FSMG.β X Y))
                             (B.β (h X) (h Y))
                  P = h*. -β X Y
                  Q : Square (ap₂ B._⊗_ q q')
                             (ap₂ B._⊗_ q' q)
                             (B.β (h X) (h Y))
                             (B.β ((f ♯) X) ((f ♯) Y))
                  Q = β-nat B* q q'
              in (P □∙₁□ Q))
      λ X → B.is-groupoid (h X) ((f ♯) X)


  ♯-uniq-⊗ : (f : A → B)
             (h : FSMG A → B)
             (h* : S.SMG*Fun*Sq (FSMG* A) B* h)
             (p : h ∘ η ≡ f)
             (X Y : FSMG A)
             → ♯-uniq f h h* p (X ⊗ Y) ≡ let open S in
              (h* .-⊗ X Y ∙ ap₂ B._⊗_ (♯-uniq f h h* p X) (♯-uniq f h h* p Y))
  ♯-uniq-⊗ f h h* p X Y = refl


  ♭-retract : retract _♭ (λ g → (g ♯) , (g ♯*))
  ♭-retract (g , g*) =
    let open S
        nat = (λ x → sym (♯-uniq ((g , g*) ♭) g g* refl x))
        g♭ = (g , g*) ♭
        in
        S.SMG*Fun*Sq≡ {f = g♭ ♯} {g = g}
        (g♭ ♯*) g* (smg*nat*sq nat
          (λ i j → (g* .-𝕀) (~ i ∨ j))
          λ X Y → forceSquare (□-inv (sym (ap₂ B._⊗_ (nat X) (nat Y))) (g* .-⊗ X Y))
          -- S.-⊗ g* X Y (~ i ∨ j)
        )
    -- ΣPathP ((funExt (λ x → sym (♯-uniq ((g , g*) ♭) g g* refl x)) , {! !}))

  univ : isEquiv _♭
  univ = isoToIsEquiv (
    iso _♭ (λ f → f ♯ , f ♯*)
      (λ _ → refl)
      ♭-retract
    )

isFreeFSMG : {A : Type ℓ} → isFreeSMG (FSMG* A) η ℓ'
isFreeFSMG {A = A} B B* = Univ.univ A B B*

-- fsmg on groupoid truncation

module _ {ℓ} (A : Type ℓ) where

  private
    to : FSMG A → FSMG (∥ A ∥ 3)
    to = (η ∘ ∣_∣) ♯
      where open Univ A _ (FSMG* _)

    from : FSMG (∥ A ∥ 3) → FSMG A
    from = Trunc.rec is-groupoid η ♯
      where open Univ (∥ A ∥ 3) _ (FSMG* A)

    to-from : (X : FSMG (∥ A ∥ 3)) → to (from X) ≡ X
    to-from = FSMG*Elim*Set.elim (∥ A ∥ 3)
      (Trunc.elim (λ _ → isOfHLevelPath 3 is-groupoid _ _) λ _ → refl)
      refl
      (λ p q i → p i ⊗ q i)
      (λ p q r i j → α (p j) (q j) (r j) i)
      (λ p i j → Λ (p j) i)
      (λ p i j → ρ (p j) i)
      (λ p q i j → β (p j) (q j) i)
      (λ _ → is-groupoid _ _)

    from-to : (X : FSMG A) → from (to X) ≡ X
    from-to = FSMG*Elim*Set.elim A
      (λ _ → refl)
      refl
      (λ p q i → p i ⊗ q i)
      (λ p q r i j → α (p j) (q j) (r j) i)
      (λ p i j → Λ (p j) i)
      (λ p i j → ρ (p j) i)
      (λ p q i j → β (p j) (q j) i)
      (λ _ → is-groupoid _ _)

  FSMG≃FSMGTrunc : FSMG A ≃ FSMG (∥ A ∥ 3)
  FSMG≃FSMGTrunc = isoToEquiv (iso to from to-from from-to)
