module En.YB.Free where

open import En.Prelude
open import En.SList.Base
open import En.SList.0Cells
open import En.YB.Base hiding ( _⊳_ ; YBActHom )
import En.YB.Base as Base
open import En.YB.Swap using ( module Swap )
open import En.YB.Braid using ( module Braid )

module _ {ℓ ℓ' ℓ''} {A : Type ℓ} {C : Type ℓ'} {D : Type ℓ''}
  {ActC : YBAct A C} {ActD : YBAct A D} {f : C → D} where

  private
    module C where
      open YBAct ActC public
      open YBAct⊳ ActC public
      open Swap ActC public
    module D where
      open YBAct ActD public
      open YBAct⊳ ActD public
      open Swap ActD public

  module _ (h : Base.YBActHom ActC ActD f) where

    -⊳∷ : (x : A) {u : C} {v : D} → f u ≡ v → f (x C.▸ u) ≡ x D.▸ v
    -⊳∷ x {u} p = h .-▸ x u ∙ ap (x D.▸_) p

    --                           g₆ ────σ x y v────→ h₇
    --                           ↑                   ↑
    --                 x ▸ y ▸ p │         □         │ y ▸ x ▸ p
    --                           │                   │
    --                           c₂ ──σ x y (f u)──→ d₃
    --                           ↑                   ↑
    -- -▸ x (y ▸ u) ∙ x ▸ -▸ y u │       ₀₂₃₅        │ -▸ y (x ▸ u) ∙ y ▸ -▸ x u
    --                           │                   │
    --                           a₀ ──f (σ x y u)──→ f₅
    --
    -⊳-swap : (x y : A) {u : C} {v : D} (p : f u ≡ v)
      → Square (-⊳∷ x (-⊳∷ y p)) (-⊳∷ y (-⊳∷ x p)) (ap f (C.σ x y u)) (D.σ x y v)
    -⊳-swap x y {u} p =
      (h .-σ x y u ⬡₀₂₃₅∙₂□ homotopyNaturalSq (D.σ x y) p) □∙₀⬭ B x y □∙₂⬭ B y x
      where
        B : (a b : A) → Bigon (h .-▸ a (b C.▸ u) ∙ ap (a D.▸_) (h .-▸ b u) ∙ ap (λ v → a D.▸ b D.▸ v) p)
                              (-⊳∷ a (-⊳∷ b p))
        B a b = ap (h .-▸ a (b C.▸ u) ∙_) (sym (ap-∙ (a D.▸_) (h .-▸ b u) (ap (b D.▸_) p)))

    -⊳ : (xs : SList A) (w : C) → f (xs C.⊳ w) ≡ xs D.⊳ f w
    -⊳ xs w =
      SListRecPaths.rec (λ xs → f (xs C.⊳ w)) (λ xs → xs D.⊳ f w)
        refl (λ x → -⊳∷ x) (λ x y → -⊳-swap x y) D.isGpd xs


module Free {ℓ ℓ'} {A : Type ℓ} {C : Type ℓ'} (Act : YBAct A C) where

  open YBAct Act
  open YBAct⊳ Act
  open Swap Act
  open Braid Act

  private
    module SL where
      open Swap (SListYBAct {A = A}) public

      YBActHom : (SList A → C) → Type _
      YBActHom = Base.YBActHom SListYBAct Act

  module _ (w : C) where

    ⊳-hom : SL.YBActHom (_⊳ w)
    ⊳-hom .-▸ x xs = refl
    ⊳-hom .-σ x y xs = ⬡∙→⬡₀₂₃₅ (⬡∙∙→⬡∙ (⬡refl₀₀₀₁₁₁ (σ x y (xs ⊳ w))))

  _♯ : C → Σ (SList A → C) SL.YBActHom
  w ♯ = _⊳ w , ⊳-hom w

  _♭ : Σ (SList A → C) SL.YBActHom → C
  g ♭ = g .fst nil

  ♭♯ : (w : C) → (w ♯) ♭ ≡ w
  ♭♯ w = refl

  module _ {f g : SList A → C} (hf : SL.YBActHom f) (hg : SL.YBActHom g) where

    hom≡ : (H : (xs : SList A) → f xs ≡ g xs)
      → ((x : A) (xs : SList A) → Square (hf .-▸ x xs) (hg .-▸ x xs) (H (x :: xs)) (ap (x ▸_) (H xs)))
      → Path (Σ (SList A → C) SL.YBActHom) (f , hf) (g , hg)
    hom≡ H N i .fst xs = H xs i
    hom≡ H N i .snd .-▸ x xs = N x xs i
    hom≡ H N i .snd .-σ =
      isProp→PathP
        {B = λ i → (x y : A) (v : SList A)
          → Hexagon₀₂₃₅ (N x (y :: v) i) (ap (x ▸_) (N y v i)) (σ x y (H v i))
                        (ap (y ▸_) (N x v i)) (N y (x :: v) i) (ap (λ xs → H xs i) (swap x y v))}
        (λ i → isPropΠ3 λ _ _ _ → isGroupoid→isPropSquare isGpd)
        (hf .-σ) (hg .-σ) i

  ♯♭ : (g : Σ (SList A → C) SL.YBActHom) → (g ♭) ♯ ≡ g
  ♯♭ (g , hg) = sym (hom≡ hg (⊳-hom (g nil)) H (λ x xs → △∙→△₀₁₂₂ refl))
    where
      H : (xs : SList A) → g xs ≡ xs ⊳ g nil
      H = SListRecPaths.rec g (_⊳ g nil) refl (λ x → -⊳∷ hg x) (λ x y → -⊳-swap hg x y) isGpd

  univ : isEquiv _♭
  univ = isoToIsEquiv (iso _♭ _♯ ♭♯ ♯♭)

  ⊳-++-σ⊳ : (x : A) (ys v : SList A) (w : C)
    → Square (ap (x ▸_) (⊳-++ ys v w)) (⊳-++ ys (x :: v) w)
             (ap (_⊳ w) (SL.σ⊳ x ys v)) (σ⊳ x ys (v ⊳ w))
  ⊳-++-σ⊳ x ys v w = □∙→□ (sym (ap (λ L i → L i .fst ys) E))
    where
      P : SList A → C
      P ys = x ▸ (ys ++ v) ⊳ w
      hP : SL.YBActHom P
      hP .-▸ y ys = σ x y ((ys ++ v) ⊳ w)
      hP .-σ y z ys = ⬡∙→⬡₀₂₃₅ (⬡→⬡∙ (yb x y z ((ys ++ v) ⊳ w)))
      K₀ K₁ : (ys : SList A) → P ys ≡ ys ⊳ (x ▸ v ⊳ w)
      K₀ ys = ap (_⊳ w) (SL.σ⊳ x ys v) ∙ ⊳-++ ys (x :: v) w
      K₁ ys = ap (x ▸_) (⊳-++ ys v w) ∙ σ⊳ x ys (v ⊳ w)
      N₀ : (y : A) (ys : SList A) → Square (hP .-▸ y ys) refl (K₀ (y :: ys)) (ap (y ▸_) (K₀ ys))
      N₀ y ys =
        let τ = ap (_⊳ w) (SL.σ⊳ x ys v)
            T : Triangle₀₁₂₂ (σ x y ((ys ++ v) ⊳ w)) (ap (y ▸_) τ ∙ ap (y ▸_) (⊳-++ ys (x :: v) w))
                             ((σ x y ((ys ++ v) ⊳ w) ∙ ap (y ▸_) τ) ∙ ap (y ▸_) (⊳-++ ys (x :: v) w))
            T = △∙→△₀₁₂₂ (assoc _ _ _)
            B₁ : Bigon (ap (y ▸_) τ ∙ ap (y ▸_) (⊳-++ ys (x :: v) w)) (ap (y ▸_) (K₀ ys))
            B₁ = sym (ap-∙ (y ▸_) τ (⊳-++ ys (x :: v) w))
            B₂ : Bigon ((σ x y ((ys ++ v) ⊳ w) ∙ ap (y ▸_) τ) ∙ ap (y ▸_) (⊳-++ ys (x :: v) w)) (K₀ (y :: ys))
            B₂ = ap (_∙ ap (y ▸_) (⊳-++ ys (x :: v) w))
                   (sym (ap (ap (_⊳ w)) (SL.σ⊳-cons x y ys v) ∙ ap-∙ (_⊳ w) (swap x y (ys ++ v)) (ap (y ::_) (SL.σ⊳ x ys v))))
        in □≡ refl B₁ refl B₂ T
      N₁ : (y : A) (ys : SList A) → Square (hP .-▸ y ys) refl (K₁ (y :: ys)) (ap (y ▸_) (K₁ ys))
      N₁ y ys =
        let α = ⊳-++ ys v w
            S : Square (σ x y ((ys ++ v) ⊳ w)) (σ x y (ys ⊳ v ⊳ w)) (ap (λ u → x ▸ y ▸ u) α) (ap (λ u → y ▸ x ▸ u) α)
            S = homotopyNaturalSq' (σ x y) α
            T : Triangle₀₁₂₂ (σ x y (ys ⊳ v ⊳ w)) (ap (y ▸_) (σ⊳ x ys (v ⊳ w))) (σ⊳∷ x y (σ⊳ x ys (v ⊳ w)))
            T = △∙→△₀₁₂₂ refl
            B₁ : Bigon (ap (λ u → y ▸ x ▸ u) α ∙ ap (y ▸_) (σ⊳ x ys (v ⊳ w))) (ap (y ▸_) (K₁ ys))
            B₁ = sym (ap-∙ (y ▸_) (ap (x ▸_) α) (σ⊳ x ys (v ⊳ w)))
            B₂ : Bigon (ap (λ u → x ▸ y ▸ u) α ∙ σ⊳∷ x y (σ⊳ x ys (v ⊳ w))) (K₁ (y :: ys))
            B₂ = ap (ap (λ u → x ▸ y ▸ u) α ∙_) (sym (σ⊳-cons x y ys (v ⊳ w)))
        in □≡ refl B₁ refl B₂ (S □∙₂□ T)
      L₀ L₁ : Path (Σ (SList A → C) SL.YBActHom) (P , hP) ((x ▸ v ⊳ w) ♯)
      L₀ = hom≡ hP (⊳-hom (x ▸ v ⊳ w)) K₀ N₀
      L₁ = hom≡ hP (⊳-hom (x ▸ v ⊳ w)) K₁ N₁
      E : L₀ ≡ L₁
      E = isEquiv→ap-inj univ L₀ L₁
            ((λ i → ap (_⊳ w) (SL.σ⊳-nil x v i) ∙ refl) ∙ (λ i → refl ∙ σ⊳-nil x (v ⊳ w) (~ i)))

open Free public

record SListAlg {ℓ ℓ'} (A : Type ℓ) (C : Type ℓ') : Type (ℓ-max ℓ ℓ') where
  infixr 5 _▸_
  field
    ε : C
    _▸_ : A → C → C
    σ : (x y : A) (w : C) → x ▸ y ▸ w ≡ y ▸ x ▸ w
    σ² : (x y : A) (w : C) → σ x y w ≡ sym (σ y x w)
    yb : (x y z : A) (w : C)
      → Hexagon (σ x y (z ▸ w)) (ap (y ▸_) (σ x z w)) (σ y z (x ▸ w))
          (ap (z ▸_) (σ x y w)) (σ x z (y ▸ w)) (ap (x ▸_) (σ y z w))
    isGpd : isGroupoid C

SListAlg≃×YBAct : ∀ {ℓ ℓ'} {A : Type ℓ} {C : Type ℓ'} → SListAlg A C ≃ C × YBAct A C
SListAlg≃×YBAct {A = A} {C = C} = isoToEquiv i
  where
    open Iso
    open SListAlg
    open YBAct
    i : Iso (SListAlg A C) (C × YBAct A C)
    i .fun alg .fst = alg .ε
    i .fun alg .snd ._▸_ = alg ._▸_
    i .fun alg .snd .σ = alg .σ
    i .fun alg .snd .σ² = alg .σ²
    i .fun alg .snd .yb = alg .yb
    i .fun alg .snd .isGpd = alg .isGpd
    i .inv (w , Act) .ε = w
    i .inv (w , Act) ._▸_ = Act ._▸_
    i .inv (w , Act) .σ = Act .σ
    i .inv (w , Act) .σ² = Act .σ²
    i .inv (w , Act) .yb = Act .yb
    i .inv (w , Act) .isGpd = Act .isGpd
    i .sec _ = refl
    i .ret _ = refl
