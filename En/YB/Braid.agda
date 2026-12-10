module En.YB.Braid where

open import En.Prelude
open import En.SList.Base
open import En.SList.0Cells
open import En.YB.Base hiding ( _⊳_ )
open import En.YB.Swap using ( module Swap )

module Braid {ℓ ℓ'} {A : Type ℓ} {C : Type ℓ'} (Act : YBAct A C) where

  open YBAct Act
  open YBAct⊳ Act
  open Swap Act

  ⊳-++ : (xs ys : SList A) (w : C) → (xs ++ ys) ⊳ w ≡ xs ⊳ ys ⊳ w
  ⊳-++ xs ys w =
    SListRecPaths.rec (λ xs → (xs ++ ys) ⊳ w) (λ xs → xs ⊳ ys ⊳ w)
      refl (λ x → ap (x ▸_)) (λ x y → homotopyNaturalSq (σ x y)) isGpd xs

  opaque
    unfolding σ⊳

    σ⊳-cons-fill : (x z : A) (zs : SList A) (v : C)
      → Triangle₀₁₂₂ (sym (σ x z (zs ⊳ v))) (σ⊳ x (z :: zs) v) (ap (z ▸_) (σ⊳ x zs v))
    σ⊳-cons-fill x z zs v = ∙-fill₀₁₂₂ (σ x z (zs ⊳ v)) (ap (z ▸_) (σ⊳ x zs v))

  opaque
    --                        b₁' ───────────────────z ▸ ⊳-++ x1s ys (x ▸ w)────────────────────→ c₂'
    --                        ↑  \                                                              /↑
    --                        │   \                                                            / │
    --                        │    \                            □                             /  │
    --                        │     \                                                        /   │
    --                        │      \                                                      /    │
    --                        │       \                                                    /     │
    --                        │        b₁ ───────────z ▸ ⊳-++ xs ys (x ▸ w)────────────→ c₂      │
    --                        │        ↑                                                 ↑       │
    -- σ⊳ x (z :: xs ++ ys) w │   □    │ z ▸ σ⊳ x (xs ++ ys) w  □     z ▸ xs ⊳ σ⊳ x ys w │   □   │ z ▸ xs ⊳ σ⊳ x ys w
    --                        │        │                                                 │       │
    --                        │        a₀ ──z ▸ (x ▸ ⊳-++ xs ys w ∙ σ⊳ x xs (ys ⊳ w))──→ d₃      │
    --                        │       /                                                    \     │
    --                        │      /                                                      \    │
    --                        │     /                           □                            \   │
    --                        │    /                                                          \  │
    --                        │   σ x z ((xs ++ ys) ⊳ w)⁻¹                                     \ │
    --                        │  v                                                              \│
    --                        a₀' ───────x ▸ z ▸ ⊳-++ xs ys w ∙ σ⊳ x (z :: xs) (ys ⊳ w)────────→ d₃'
    --
    σ⊳-++ : (x : A) (xs ys : SList A) (w : C)
      → ⬠₀₁₂₃ (σ⊳ x (xs ++ ys) w) (⊳-++ xs ys (x ▸ w)) (ap (xs ⊳_) (σ⊳ x ys w))
              (σ⊳ x xs (ys ⊳ w)) (ap (x ▸_) (⊳-++ xs ys w))
    σ⊳-++ x xs ys w =
      SListRecSquares.rec (λ xs → σ⊳ x (xs ++ ys) w) (λ xs → ap (xs ⊳_) (σ⊳ x ys w))
        (λ xs → ap (x ▸_) (⊳-++ xs ys w) ∙ σ⊳ x xs (ys ⊳ w)) (λ xs → ⊳-++ xs ys (x ▸ w))
        (⬭refl₀₁₁₀ (σ⊳ x ys w) □∙₃⬭ (rUnit refl ∙ ap (refl ∙_) (sym (σ⊳-nil x (ys ⊳ w)))))
        (λ z {xs} S →
          --                          b₁ ──x ▸ z ▸ ⊳-++ xs ys w───→ c₂ ───σ⊳ x (z :: xs) (ys ⊳ w)───→ f₅
          --                          ↑                             ↑                                 ║
          -- σ x z ((xs ++ ys) ⊳ w)⁻¹ │              □              │ σ x z (xs ⊳ ys ⊳ w)⁻¹     □     ║
          --                          │                             │                                 ║
          --                          a₀ ──z ▸ x ▸ ⊳-++ xs ys w───→ d₃ ────z ▸ σ⊳ x xs (ys ⊳ w)─────→ e₄
          --
          let S₃ = (□-symⱼ (homotopyNaturalSq' (σ x z) (⊳-++ xs ys w))
                     □∙₂□ σ⊳-cons-fill x z xs (ys ⊳ w))
                   □∙₃⬭ sym (ap-∙ (z ▸_) _ _)
          in □-slide (□worm (σ⊳-cons-fill x z (xs ++ ys) w)
                            (⬭refl₀₀₁₁ (ap (z ▸_) (⊳-++ xs ys (x ▸ w))))
                            (⬭refl₀₀₁₁ (ap (λ v → z ▸ xs ⊳ v) (σ⊳ x ys w)))
                            S₃)
                     (□-ap (z ▸_) S))
        isGpd xs

  β⊳∷ : (x : A) (ys : SList A) {a b : C} → a ≡ ys ⊳ b → x ▸ a ≡ ys ⊳ (x ▸ b)
  β⊳∷ x ys {b = b} p = ap (x ▸_) p ∙ σ⊳ x ys b

  opaque
    --                       b₁' ───────────────────────────────────────────────ys ⊳ σ x y b───────────────────────────────────────────────→ c₂'
    --                       ↑  \                                                                                                           /↑
    --                       │   \                                                                                                         / │
    --                       │    \                                                  □                                                    /  │
    --                       │     \                                                                                                     /   │
    --                       │      \                                                                                                   /    │
    --                       │       \                                                                                                 /     │
    --                       │        b₁ ───────────────────────────────────────ys ⊳ σ x y b───────────────────────────────────────→ c₂      │
    --                       │        ↑                                                                                              ↑       │
    -- β⊳∷ x ys (β⊳∷ y ys p) │   □    │ x ▸ y ▸ p ∙ x ▸ σ⊳ y ys b ∙ σ⊳ x ys (y ▸ b)  □   y ▸ x ▸ p ∙ y ▸ σ⊳ x ys b ∙ σ⊳ y ys (x ▸ b) │   □   │ β⊳∷ y ys (β⊳∷ x ys p)
    --                       │        │                                                                                              │       │
    --                       │        a₀ ─────────────────────────────────────────σ x y a──────────────────────────────────────────→ d₃      │
    --                       │       /                                                                                                 \     │
    --                       │      /                                                                                                   \    │
    --                       │     /                                                 □                                                   \   │
    --                       │    /                                                                                                       \  │
    --                       │   /                                                                                                         \ │
    --                       │  /                                                                                                           \│
    --                       a₀' ─────────────────────────────────────────────────σ x y a──────────────────────────────────────────────────→ d₃'
    --
    β⊳-swap : (x y : A) (ys : SList A) {a b : C} (p : a ≡ ys ⊳ b)
      → Square (β⊳∷ x ys (β⊳∷ y ys p)) (β⊳∷ y ys (β⊳∷ x ys p)) (σ x y a) (ap (ys ⊳_) (σ x y b))
    β⊳-swap x y ys {a} {b} p =
      let S : Square (ap (λ v → x ▸ y ▸ v) p) (ap (λ v → y ▸ x ▸ v) p) (σ x y a) (σ x y (ys ⊳ b))
          S = homotopyNaturalSq (σ x y) p
          H : Hexagon₀₂₃₅ (ap (x ▸_) (σ⊳ y ys b)) (σ⊳ x ys (y ▸ b)) (ap (ys ⊳_) (σ x y b))
                          (σ⊳ y ys (x ▸ b)) (ap (y ▸_) (σ⊳ x ys b)) (σ x y (ys ⊳ b))
          H = ⬡∙∙→⬡₀₂₃₅ (yb⊳∙∙ x y ys b)
          B₀ : Bigon (ap (λ v → x ▸ y ▸ v) p ∙ ap (x ▸_) (σ⊳ y ys b) ∙ σ⊳ x ys (y ▸ b)) (β⊳∷ x ys (β⊳∷ y ys p))
          B₀ = assoc _ _ _ ∙ ap (_∙ σ⊳ x ys (y ▸ b)) (sym (ap-∙ (x ▸_) (ap (y ▸_) p) (σ⊳ y ys b)))
          B₂ : Bigon (ap (λ v → y ▸ x ▸ v) p ∙ ap (y ▸_) (σ⊳ x ys b) ∙ σ⊳ y ys (x ▸ b)) (β⊳∷ y ys (β⊳∷ x ys p))
          B₂ = assoc _ _ _ ∙ ap (_∙ σ⊳ y ys (x ▸ b)) (sym (ap-∙ (y ▸_) (ap (x ▸_) p) (σ⊳ x ys b)))
      in □≡ B₀ refl B₂ refl (S □∙₁□ H)

  opaque
    β⊳ : (xs ys : SList A) (w : C) → xs ⊳ ys ⊳ w ≡ ys ⊳ xs ⊳ w
    β⊳ xs ys w =
      SListRecPaths.rec (λ xs → xs ⊳ ys ⊳ w) (λ xs → ys ⊳ xs ⊳ w)
        refl
        (λ x {xs} → β⊳∷ x ys)
        (λ x y {xs} → β⊳-swap x y ys)
        isGpd
        xs

  opaque
    unfolding β⊳

    β⊳-nil : (ys : SList A) (w : C) → β⊳ nil ys w ≡ refl
    β⊳-nil ys w = refl

    β⊳-cons : (x : A) (xs ys : SList A) (w : C)
      → β⊳ (x :: xs) ys w ≡ ap (x ▸_) (β⊳ xs ys w) ∙ σ⊳ x ys (xs ⊳ w)
    β⊳-cons x xs ys w = refl

  β⊳-nil-right : (ys : SList A) (w : C) → β⊳ ys nil w ≡ refl
  β⊳-nil-right ys w =
    SListRec2Paths.rec _ _ (λ ys → β⊳ ys nil w) (λ _ → refl)
      (β⊳-nil nil w)
      (λ y {ys} p →
        β⊳-cons y ys nil w
        ∙ (λ i → ap (y ▸_) (p i) ∙ σ⊳-nil y (ys ⊳ w) i)
        ∙ sym (rUnit refl))
      isGpd
      ys

  σ⊳-inv : (x : A) (ys : SList A) (w : C) → σ⊳ x ys w ≡ sym (β⊳ ys (x :: nil) w)
  σ⊳-inv x ys w =
    SListRec2Paths.rec _ _ (λ ys → σ⊳ x ys w) (λ ys → sym (β⊳ ys (x :: nil) w))
      (σ⊳-nil x w ∙ sym (ap sym (β⊳-nil (x :: nil) w)))
      (λ y {ys} p →
        σ⊳ x (y :: ys) w
          ≡⟨ σ⊳-cons x y ys w ⟩
        σ⊳∷ x y (σ⊳ x ys w)
          ≡⟨ (λ i → σ² x y (ys ⊳ w) i ∙ ap (y ▸_) (p i)) ⟩
        sym (σ y x (ys ⊳ w)) ∙ sym (ap (y ▸_) (β⊳ ys (x :: nil) w))
          ≡⟨ sym (sym-∙ (ap (y ▸_) (β⊳ ys (x :: nil) w)) (σ y x (ys ⊳ w))) ⟩
        sym (ap (y ▸_) (β⊳ ys (x :: nil) w) ∙ σ y x (ys ⊳ w))
          ≡⟨ ap (λ q → sym (ap (y ▸_) (β⊳ ys (x :: nil) w) ∙ q)) (sym (σ⊳-[-] y x (ys ⊳ w))) ⟩
        sym (ap (y ▸_) (β⊳ ys (x :: nil) w) ∙ σ⊳ y (x :: nil) (ys ⊳ w))
          ≡⟨ ap sym (sym (β⊳-cons y ys (x :: nil) w)) ⟩
        sym (β⊳ (y :: ys) (x :: nil) w)
        ∎)
      isGpd
      ys

  --                        b₁ ────────────x ▸ ⊳-++ ys zs (xs ⊳ w)─────────────→ c₂ ───σ⊳ x ys (zs ⊳ xs ⊳ w)───→ f₅
  --                        ↑                                                    ↑                               ↑
  -- x ▸ β⊳ xs (ys ++ zs) w │                         □                          │ x ▸ ys ⊳ β⊳ xs zs w     □     │ ys ⊳ x ▸ β⊳ xs zs w
  --                        │                                                    │                               │
  --                        a₀ ──x ▸ (xs ⊳ ⊳-++ ys zs w ∙ β⊳ xs ys (zs ⊳ w))───→ d₃ ───σ⊳ x ys (xs ⊳ zs ⊳ w)───→ e₄
  --
  --                          b₁ ───────────────⊳-++ ys zs (x ▸ xs ⊳ w)───────────────→ c₂
  --                          ↑                                                         ↑
  -- σ⊳ x (ys ++ zs) (xs ⊳ w) │                          ₀₁₂₃                           │ ys ⊳ σ⊳ x zs (xs ⊳ w)
  --                          │                                                         │
  --                          a₀ ──x ▸ ⊳-++ ys zs (xs ⊳ w)──∙──σ⊳ x ys (zs ⊳ xs ⊳ w)──→ d₃
  --
  --                           b₁' ────────────────────────────────────────────⊳-++ ys zs (x ▸ xs ⊳ w)─────────────────────────────────────────────→ c₂'
  --                           ↑  \                                                                                                                 /↑
  --                           │   \                                                                                                               / │
  --                           │    \                                                     □                                                       /  │
  --                           │     \                                                                                                           /   │
  --                           │      \                                                                                                         /    │
  --                           │       \                                                                                                       /     │
  --                           │        b₁ ────────────────────────────────────⊳-++ ys zs (x ▸ xs ⊳ w)─────────────────────────────────────→ c₂      │
  --                           │        ↑                                                                                                    ↑       │
  -- β⊳ (x :: xs) (ys ++ zs) w │   □    │ x ▸ β⊳ xs (ys ++ zs) w ∙ σ⊳ x (ys ++ zs) (xs ⊳ w)  □   ys ⊳ x ▸ β⊳ xs zs w ∙ ys ⊳ σ⊳ x zs (xs ⊳ w) │   □   │ ys ⊳ β⊳ (x :: xs) zs w
  --                           │        │                                                                                                    │       │
  --                           │        a₀ ──────────────x ▸ (xs ⊳ ⊳-++ ys zs w ∙ β⊳ xs ys (zs ⊳ w)) ∙ σ⊳ x ys (xs ⊳ zs ⊳ w)───────────────→ d₃      │
  --                           │       /                                                                                                       \     │
  --                           │      /                                                                                                         \    │
  --                           │     /                                                    □                                                      \   │
  --                           │    /                                                                                                             \  │
  --                           │   /                                                                                                               \ │
  --                           │  /                                                                                                                 \│
  --                           a₀' ────────────────────────────────x ▸ xs ⊳ ⊳-++ ys zs w ∙ β⊳ (x :: xs) ys (zs ⊳ w)────────────────────────────────→ d₃'
  --
  β⊳-++ : (xs ys zs : SList A) (w : C)
    → Pentagon∙ (β⊳ xs (ys ++ zs) w) (⊳-++ ys zs (xs ⊳ w)) (ap (ys ⊳_) (β⊳ xs zs w))
                (β⊳ xs ys (zs ⊳ w)) (ap (xs ⊳_) (⊳-++ ys zs w))
  β⊳-++ xs ys zs w = ⬠₀₁₂₃→⬠∙ (β⊳-++-□ xs)
    where
      β⊳-++-□ : (xs : SList A)
        → ⬠₀₁₂₃ (β⊳ xs (ys ++ zs) w) (⊳-++ ys zs (xs ⊳ w)) (ap (ys ⊳_) (β⊳ xs zs w))
                (β⊳ xs ys (zs ⊳ w)) (ap (xs ⊳_) (⊳-++ ys zs w))
      β⊳-++-□ =
        SListRecSquares.rec (λ xs → β⊳ xs (ys ++ zs) w) (λ xs → ap (ys ⊳_) (β⊳ xs zs w))
          (λ xs → ap (xs ⊳_) (⊳-++ ys zs w) ∙ β⊳ xs ys (zs ⊳ w)) (λ xs → ⊳-++ ys zs (xs ⊳ w))
          (□≡ (sym (β⊳-nil (ys ++ zs) w)) refl
              (ap (ap (ys ⊳_)) (sym (β⊳-nil zs w)))
              (ap (⊳-++ ys zs w ∙_) (sym (β⊳-nil ys (zs ⊳ w))))
              (⬭→⬭₀₀₁₁ (rUnit (⊳-++ ys zs w))))
          (λ x {xs} S →
            let S₀ : Square (ap (x ▸_) (β⊳ xs (ys ++ zs) w)) (ap (x ▸_) (ap (ys ⊳_) (β⊳ xs zs w)))
                            (ap (x ▸_) (ap (xs ⊳_) (⊳-++ ys zs w) ∙ β⊳ xs ys (zs ⊳ w))) (ap (x ▸_) (⊳-++ ys zs (xs ⊳ w)))
                S₀ = □-ap (x ▸_) S
                S₁ : Square (ap (λ v → x ▸ ys ⊳ v) (β⊳ xs zs w)) (ap (λ v → ys ⊳ x ▸ v) (β⊳ xs zs w))
                            (σ⊳ x ys (xs ⊳ zs ⊳ w)) (σ⊳ x ys (zs ⊳ xs ⊳ w))
                S₁ = homotopyNaturalSq (σ⊳ x ys) (β⊳ xs zs w)
                P : ⬠₀₁₂₃ (σ⊳ x (ys ++ zs) (xs ⊳ w)) (⊳-++ ys zs (x ▸ xs ⊳ w)) (ap (ys ⊳_) (σ⊳ x zs (xs ⊳ w)))
                          (σ⊳ x ys (zs ⊳ xs ⊳ w)) (ap (x ▸_) (⊳-++ ys zs (xs ⊳ w)))
                P = σ⊳-++ x ys zs (xs ⊳ w)
                B₀ : Bigon (ap (x ▸_) (β⊳ xs (ys ++ zs) w) ∙ σ⊳ x (ys ++ zs) (xs ⊳ w)) (β⊳ (x :: xs) (ys ++ zs) w)
                B₀ = sym (β⊳-cons x xs (ys ++ zs) w)
                B₂ : Bigon (ap (ys ⊳_) (ap (x ▸_) (β⊳ xs zs w)) ∙ ap (ys ⊳_) (σ⊳ x zs (xs ⊳ w))) (ap (ys ⊳_) (β⊳ (x :: xs) zs w))
                B₂ = sym (ap-∙ (ys ⊳_) _ _) ∙ ap (ap (ys ⊳_)) (sym (β⊳-cons x xs zs w))
                B₃ : Bigon (ap (x ▸_) (ap (xs ⊳_) (⊳-++ ys zs w) ∙ β⊳ xs ys (zs ⊳ w)) ∙ σ⊳ x ys (xs ⊳ zs ⊳ w))
                           (ap (x ▸_) (ap (xs ⊳_) (⊳-++ ys zs w)) ∙ β⊳ (x :: xs) ys (zs ⊳ w))
                B₃ = ap (_∙ σ⊳ x ys (xs ⊳ zs ⊳ w)) (ap-∙ (x ▸_) _ _) ∙ sym (assoc _ _ _)
                     ∙ ap (ap (x ▸_) (ap (xs ⊳_) (⊳-++ ys zs w)) ∙_) (sym (β⊳-cons x xs ys (zs ⊳ w)))
            in □≡ B₀ refl B₂ B₃ ((S₀ □∙₂□ S₁) □∙₁□ P))
          isGpd

  β⊳² : (xs ys : SList A) (w : C) → β⊳ xs ys w ≡ sym (β⊳ ys xs w)
  β⊳² xs ys w =
    SListRec2Paths.rec _ _ (λ xs → β⊳ xs ys w) (λ xs → sym (β⊳ ys xs w))
      (β⊳-nil ys w ∙ sym (ap sym (β⊳-nil-right ys w)))
      (λ x {xs} p →
        β⊳ (x :: xs) ys w
          ≡⟨ β⊳-cons x xs ys w ⟩
        ap (x ▸_) (β⊳ xs ys w) ∙ σ⊳ x ys (xs ⊳ w)
          ≡⟨ (λ i → ap (x ▸_) (p i) ∙ σ⊳-inv x ys (xs ⊳ w) i) ⟩
        sym (ap (x ▸_) (β⊳ ys xs w)) ∙ sym (β⊳ ys (x :: nil) (xs ⊳ w))
          ≡⟨ sym (sym-∙ (β⊳ ys (x :: nil) (xs ⊳ w)) (ap (x ▸_) (β⊳ ys xs w))) ⟩
        sym (β⊳ ys (x :: nil) (xs ⊳ w) ∙ ap (x ▸_) (β⊳ ys xs w))
          ≡⟨ ap sym (sym (β⊳-++-[-] x xs ys)) ⟩
        sym (β⊳ ys (x :: xs) w)
        ∎)
      isGpd
      xs
    where
      β⊳-++-[-] : (x : A) (xs ys : SList A)
        → β⊳ ys (x :: xs) w ≡ β⊳ ys (x :: nil) (xs ⊳ w) ∙ ap (x ▸_) (β⊳ ys xs w)
      β⊳-++-[-] x xs ys = rUnit _ ∙ β⊳-++ ys (x :: nil) xs w ∙ sym (lUnit _)

open Braid public
