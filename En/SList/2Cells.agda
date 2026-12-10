module En.SList.2Cells where

open import En.Prelude
open import En.SList.0Cells
open import En.SList.1Cells
open import En.SList.Base
open import En.YB.Base
open import En.YB.Braid using ( module Braid )
open import En.YB.Free using ( module Free )
import En.SMG as S hiding (SMG* ; SMG*Fun)

private
  variable
    A : Type ℓ

  module SL {ℓ} {A : Type ℓ} where
    open Braid (SListYBAct {A = A}) public
    open Free (SListYBAct {A = A}) public

open SL

module _ (X Y : SList A) where

  opaque
    unfolding ++-α
    ++-▽ : Triangle₀₂₂₁ (sym (++-α X nil Y)) (ap (_++ Y) (++-ρ X)) (ap (X ++_) (++-Λ Y))
    ++-▽ =
      SListRecSquares.rec (λ X → ap (X ++_) (++-Λ Y)) (λ X → ap (_++ Y) (++-ρ X)) (λ X → sym (++-α X nil Y)) (λ _ → refl)
        refl (λ x → □-ap (x ::_)) is-groupoid X

module _ (W X Y Z : SList A) where
  opaque
    ++-⬠₌ : ((W ++ X) ++ Y) ++ Z ≡ W ++ X ++ Y ++ Z
    ++-⬠₌ =
      SListRecPaths.rec (λ W → ((W ++ X) ++ Y) ++ Z) (λ W → W ++ X ++ Y ++ Z)
        (++-α X Y Z) (λ x → ap (x ::_)) (λ x y → homotopyNaturalSq (swap x y)) is-groupoid W

module _ (W X Y Z : SList A) where
  opaque
    unfolding ++-⬠₌ ++-α
    ++-⬠₁ : Triangle₀₁₂₀ (sym (++-α (W ++ X) Y Z)) (++-⬠₌ W X Y Z) (++-α W X (Y ++ Z))
    ++-⬠₁ =
      SListRecSquares.rec (λ W → sym (++-α (W ++ X) Y Z)) (λ W → ++-α W X (Y ++ Z)) (λ _ → refl) (λ W → ++-⬠₌ W X Y Z)
        (λ i j → ++-α X Y Z (i ∨ ~ j)) (λ x → □-ap (x ::_)) is-groupoid W

    ++-⬠₂ : Square
            (ap (_++ Z) (++-α W X Y))
            (sym (ap (_++_ W) (++-α X Y Z)))
            (++-⬠₌ W X Y Z) (++-α W (X ++ Y) Z)
    ++-⬠₂ =
      SListRecSquares.rec (λ W → ap (_++ Z) (++-α W X Y)) (λ W → sym (ap (W ++_) (++-α X Y Z))) (λ W → ++-⬠₌ W X Y Z) (λ W → ++-α W (X ++ Y) Z)
        (λ i j → ++-α X Y Z (i ∧ ~ j)) (λ x → □-ap (x ::_)) is-groupoid W

module _ (Y Z : SList A) where
  opaque
    unfolding ++-α

    ρ-α : Bigon (ap (_++ Z) (++-ρ Y)) (++-α Y nil Z)
    ρ-α = SListRec2Paths.rec _ _ (λ Y → ap (_++ Z) (++-ρ Y)) (λ Y → ++-α Y nil Z) refl (λ y → ap (ap (y ::_))) is-groupoid Y

    ρ-++ : Triangle₀₁₂₂ (++-α Y Z nil) (ap (Y ++_) (++-ρ Z)) (++-ρ (Y ++ Z))
    ρ-++ =
      SListRecSquares.rec (λ Y → ++-α Y Z nil) (λ _ → refl) (λ Y → ++-ρ (Y ++ Z)) (λ Y → ap (Y ++_) (++-ρ Z))
        (⬭refl₀₀₁₁ (++-ρ Z)) (λ y → □-ap (y ::_)) is-groupoid Y

module _ (Y : SList A) where

  --               b₁ ─────x :: β X Y─────→ c₂ ──────σ⊳ x Y X───────→ f₅
  --               ↑                        ↑                         ↑
  -- x :: X ++ ρ Y │           □            │ x :: Y ++ ρ X     □     │ Y ++ x :: ρ X
  --               │                        │                         │
  --               a₀ ──x :: β⊳ X Y nil───→ d₃ ──σ⊳ x Y (X ++ nil)──→ e₄
  --
  --               b₁' ─────────────────────β (x :: X) Y──────────────────────→ c₂'
  --               ↑  \                                                        /↑
  --               │   \                                                      / │
  --               │    \                         □                          /  │
  --               │     \                                                  /   │
  --               │      \                                                /    │
  --               │       \                                              /     │
  --               │        b₁ ─────────x :: β X Y ∙ σ⊳ x Y X─────────→ c₂      │
  --               │        ↑                                           ↑       │
  -- x :: X ++ ρ Y │   □    │ x :: X ++ ρ Y       □       Y ++ x :: ρ X │   □   │ Y ++ x :: ρ X
  --               │        │                                           │       │
  --               │        a₀ ──x :: β⊳ X Y nil ∙ σ⊳ x Y (X ++ nil)──→ d₃      │
  --               │       /                                              \     │
  --               │      /                                                \    │
  --               │     /                        □                         \   │
  --               │    /                                                    \  │
  --               │   /                                                      \ │
  --               │  /                                                        \│
  --               a₀' ───────────────────β⊳ (x :: X) Y nil───────────────────→ d₃'
  --
  ++-β-β⊳ : (X : SList A) → Square (ap (X ++_) (++-ρ Y)) (ap (Y ++_) (++-ρ X)) (β⊳ X Y nil) (++-β X Y)
  ++-β-β⊳ =
    SListRecSquares.rec (λ X → ap (X ++_) (++-ρ Y)) (λ X → ap (Y ++_) (++-ρ X)) (λ X → β⊳ X Y nil) (λ X → ++-β X Y)
      (□≡ refl refl refl (sym (β⊳-nil Y nil)) (□-inv (++-ρ Y) refl))
      (λ x {X} S →
        let S₀ : Square (ap (x ::_) (ap (X ++_) (++-ρ Y))) (ap (x ::_) (ap (Y ++_) (++-ρ X)))
                        (ap (x ::_) (β⊳ X Y nil)) (ap (x ::_) (++-β X Y))
            S₀ = □-ap (x ::_) S
            S₁ : Square (ap (λ v → x :: Y ++ v) (++-ρ X)) (ap (λ v → Y ++ x :: v) (++-ρ X))
                        (++-:: x Y (X ++ nil)) (++-:: x Y X)
            S₁ = homotopyNaturalSq (++-:: x Y) (++-ρ X)
            B₃ : Bigon (ap (x ::_) (β⊳ X Y nil) ∙ ++-:: x Y (X ++ nil)) (β⊳ (x :: X) Y nil)
            B₃ = sym (β⊳-cons x X Y nil)
        in □≡ refl refl refl B₃ (S₀ □∙₂□ S₁))
      is-groupoid

module _ (Y Z : SList A) where

  module _ (x : A) (X : SList A) where
    opaque
      unfolding ++-α

      ++-hexagon-worm-□₀ : Bigon₀₀₁₁ (++-α (x :: X) Y Z) (ap (x ::_) (++-α X Y Z))
      ++-hexagon-worm-□₀ = ⬭refl₀₀₁₁ (ap (x ::_) (++-α X Y Z))

      ++-hexagon-worm-□₁ : Triangle₀₀₂₁ (ap (x ::_) (++-β X (Y ++ Z))) (++-:: x (Y ++ Z) X) (++-β (x :: X) (Y ++ Z))
      ++-hexagon-worm-□₁ = ∙-fill₀₀₂₁ (ap (x ::_) (++-β X (Y ++ Z))) (++-:: x (Y ++ Z) X)

      --                 b₁ ───────────α Y Z (x :: X)───────────→ c₂                                    b₁ ──α Y Z (x :: X)──→ c₂
      --                 ↑                                        ↑                                     ↑                      ↑
      -- σ⊳ x (Y ++ Z) X │                  ₀₁₂₃                  │ Y ++ σ⊳ x Z X   ↦   σ⊳ x (Y ++ Z) X │         ₀₁₂₄         │ σ⊳ x Y (Z ++ X) ∙ Y ++ σ⊳ x Z X
      --                 │                                        │                                     │                      │
      --                 a₀ ──x :: α Y Z X──∙──σ⊳ x Y (Z ++ X)──→ d₃                                    a₀ ───x :: α Y Z X───→ e₄
      --
      ++-hexagon-worm-□₂ : ⬠₀₁₂₄ (++-:: x (Y ++ Z) X) (++-α Y Z (x :: X)) (ap (Y ++_) (++-:: x Z X))
                                  (++-:: x Y (Z ++ X)) (ap (x ::_) (++-α Y Z X))
      ++-hexagon-worm-□₂ = ⬠∙→⬠₀₁₂₄ (⬠₀₁₂₃→⬠∙ (σ⊳-++ x Y Z X))

      --                 b₁' ────────────────Y ++ β (x :: X) Z─────────────────→ c₂'
      --                 ↑  \                                                   ^↑
      --                 │   \                                     Y ++ σ⊳ x Z X │
      --                 │    \                      □                        /  │
      --                 │     \                                             /   │
      --                 │      \                                           /    │
      --                 │       \                                         /     │
      --                 │        b₁ ─────────Y ++ x :: β X Z──────────→ c₂      │
      --                 │        ↑                                      ↑       │
      -- σ⊳ x Y (X ++ Z) │   □    │ σ⊳ x Y (X ++ Z)  □   σ⊳ x Y (Z ++ X) │   □   │ σ⊳ x Y (Z ++ X) ∙ Y ++ σ⊳ x Z X
      --                 │        │                                      │       │
      --                 │        a₀ ─────────x :: Y ++ β X Z──────────→ d₃      │
      --                 │       /                                         \     │
      --                 │      /                                           \    │
      --                 │     /                     □                       \   │
      --                 │    /                                               \  │
      --                 │   /                                                 \ │
      --                 │  /                                                   \│
      --                 a₀' ─────────────────x :: Y ++ β X Z──────────────────→ d₃'
      --
      ++-hexagon-worm-□₃ : ⬠₀₁₂₄ (++-:: x Y (X ++ Z)) (ap (Y ++_) (++-β (x :: X) Z)) (ap (Y ++_) (++-:: x Z X))
                                  (++-:: x Y (Z ++ X)) (ap (λ v → x :: Y ++ v) (++-β X Z))
      ++-hexagon-worm-□₃ =
        □-slide (□worm (⬭refl₀₀₁₁ (++-:: x Y (X ++ Z)))
                       (□-ap (Y ++_) (∙-fill₀₀₂₁ (ap (x ::_) (++-β X Z)) (++-:: x Z X)))
                       (∙-fill₀₀₂₁ (++-:: x Y (Z ++ X)) (ap (Y ++_) (++-:: x Z X)))
                       (⬭refl₀₀₁₁ (ap (λ v → x :: Y ++ v) (++-β X Z))))
                (homotopyNaturalSq' (++-:: x Y) (++-β X Z))

      ++-hexagon-worm-□₄ : Square (ap (_++ Z) (++-:: x Y X)) (++-:: x Y (X ++ Z))
                                  (ap (x ::_) (++-α Y X Z)) (++-α Y (x :: X) Z)
      ++-hexagon-worm-□₄ = flipSquare (⊳-++-σ⊳ x Y X Z)

      ++-hexagon-worm-□₅ : Triangle₀₀₂₁ (ap (x ::_) (ap (_++ Z) (++-β X Y))) (ap (_++ Z) (++-:: x Y X))
                                         (ap (_++ Z) (++-β (x :: X) Y))
      ++-hexagon-worm-□₅ = □-ap (_++ Z) (∙-fill₀₀₂₁ (ap (x ::_) (++-β X Y)) (++-:: x Y X))

      --                   b₁' ────────────────────────────────────────────β (x :: X) (Y ++ Z)─────────────────────────────────────────────→ c₂'
      --                   ↑  \                                                                                                             ^│
      --                   │   \                                                                                             σ⊳ x (Y ++ Z) X │
      --                   │    \                                                                                                         /  │
      --                   │     \                                                                                                       /   │
      --                   │      \                                                                                                     /    │
      --                   │       \                                                                                                   /     │
      --                   │        \                                                                                                 /      │
      --                   │         \                                                                                               /       │
      --                   │          \                                                                                             /        │
      --                   │           \                                                                                           /         │
      --                   │            \                                           □                                             /          │
      --                   │             \                                                                                       /           │
      --    α (x :: X) Y Z │              \                                                                                     /            │ α Y Z (x :: X)
      --                   │               \                                                                                   /             │
      --                   │                \                                                                                 /              │
      --                   │                 \                                                                               /               │
      --                   │                  \                                                                             /                │
      --                   │           □       \                                                                           /     □           │
      --                   │                    \                                                                         /                  │
      --                   │                     \                                                                       /                   │
      --                   │                      \                                                                     /                    │
      --                   │                       b₁ ──────────────────────x :: β X (Y ++ Z)───────────────────────→ c₂                     │
      --                   │                       ↑                                                                  │                      │
      --                   │                       │ x :: α X Y Z                                        x :: α Y Z X │                      │
      --                   │                       │                                                                  ↓   σ⊳ x Y (Z ++ X) ∙  ↓
      --                   a₀' ═══════════════════ a₀                                                                 d₃ ──────────────────→ d₃'
      --                   │                       │                                                                  ↑     Y ++ σ⊳ x Z X    ↑
      --                   │                       │ x :: β X Y ++ Z                                  x :: Y ++ β X Z │                      │
      --                   │                       ↓                                                                  │                      │
      --                   │                       f₅ ─────────────────────────x :: α Y X Z─────────────────────────→ e₄                     │
      --                   │                      /                                                                     \                    │
      --                   │                     /                                                                       \                   │
      --                   │           □        /                                                                         \      □           │
      --                   │                   /                                                                           \                 │
      --                   │                  /                                                                             \                │
      --                   │                 /                                                                               \               │
      --                   │                /                                                                                 \              │
      --                   │               /                                                                                   \             │
      -- β (x :: X) Y ++ Z │              /                                                                                     \            │ Y ++ β (x :: X) Z
      --                   │             /                                                                                       \           │
      --                   │            /                                           □                                             \          │
      --                   │           /                                                                                           \         │
      --                   │          /                                                                                             \        │
      --                   │         /                                                                                               \       │
      --                   │        /                                                                                                 \      │
      --                   │       /                                                                                                   \     │
      --                   │      /                                                                                                     \    │
      --                   │     /                                                                                                       \   │
      --                   │    /                                                                                                         \  │
      --                   │   σ⊳ x Y X ++ Z                                                                                 σ⊳ x Y (X ++ Z) │
      --                   ↓  v                                                                                                             v│
      --                   f₅' ───────────────────────────────────────────────α Y (x :: X) Z───────────────────────────────────────────────→ e₄'
      --
      ++-hexagon-worm : ⬡Wormhole
        (ap (x ::_) (++-α X Y Z)) (ap (x ::_) (++-β X (Y ++ Z))) (ap (x ::_) (++-α Y Z X))
        (ap (x ::_) (ap (Y ++_) (++-β X Z))) (ap (x ::_) (++-α Y X Z)) (ap (x ::_) (ap (_++ Z) (++-β X Y)))
        (++-α (x :: X) Y Z) (++-β (x :: X) (Y ++ Z)) (++-α Y Z (x :: X))
        (ap (Y ++_) (++-β (x :: X) Z)) (++-α Y (x :: X) Z) (ap (_++ Z) (++-β (x :: X) Y))
      ++-hexagon-worm =
        ⬡worm ++-hexagon-worm-□₀ ++-hexagon-worm-□₁ ++-hexagon-worm-□₂
              ++-hexagon-worm-□₃ ++-hexagon-worm-□₄ ++-hexagon-worm-□₅

  opaque
    unfolding ++-α

    --      b₁ ──ρ (Y ++ Z)⁻¹──→ c₂
    --     ^                       \
    --    α nil Y Z   ⬡₁            α Y Z nil
    --   /                           v
    -- a₀ ────────────⬡₌────────────→ d₃
    --   \                           ^
    --    ρ Y ++ Z⁻¹  ⬡₂            Y ++ ρ Z⁻¹
    --     v                       /
    --      f₅ ───α Y nil Z────→ e₄
    --
    ++-hexagon-nil : Hexagon∙∙ (++-α nil Y Z) (++-β nil (Y ++ Z)) (++-α Y Z nil)
                               (ap (Y ++_) (++-β nil Z)) (++-α Y nil Z) (ap (_++ Z) (++-β nil Y))
    ++-hexagon-nil =
      ⬡→⬡∙∙ (hexagon (sym (ap (Y ++_) (++-ρ Z)))
                     (□-symᵢ (ρ-++ Y Z))
                     (□≡ refl (ρ-α Y Z) refl refl
                         (sym-fill₀₁₀₂ (sym (ap (_++ Z) (++-ρ Y))) (sym (ap (Y ++_) (++-ρ Z))))))

    ++-hexagon-step : (x : A) {X : SList A}
      → Hexagon∙∙ (++-α X Y Z) (++-β X (Y ++ Z)) (++-α Y Z X)
                  (ap (Y ++_) (++-β X Z)) (++-α Y X Z) (ap (_++ Z) (++-β X Y))
      → Hexagon∙∙ (++-α (x :: X) Y Z) (++-β (x :: X) (Y ++ Z)) (++-α Y Z (x :: X))
                  (ap (Y ++_) (++-β (x :: X) Z)) (++-α Y (x :: X) Z) (ap (_++ Z) (++-β (x :: X) Y))
    ++-hexagon-step x {X} H = ⬡∙∙-slide (++-hexagon-worm x X) (⬡∙∙-ap (x ::_) H)

    ++-hexagon∙∙ : (X : SList A)
      → Hexagon∙∙ (++-α X Y Z) (++-β X (Y ++ Z)) (++-α Y Z X)
                  (ap (Y ++_) (++-β X Z)) (++-α Y X Z) (ap (_++ Z) (++-β X Y))
    ++-hexagon∙∙ =
      SListRec2Paths.rec (λ X → (X ++ Y) ++ Z) (λ X → Y ++ (Z ++ X))
        (λ X → ++-α X Y Z ∙∙ ++-β X (Y ++ Z) ∙∙ ++-α Y Z X)
        (λ X → ap (_++ Z) (++-β X Y) ∙∙ ++-α Y X Z ∙∙ ap (Y ++_) (++-β X Z))
        ++-hexagon-nil
        ++-hexagon-step
        is-groupoid

module _ (X Y Z : SList A) where

  ++-hexagon : Hexagon (++-α X Y Z) (++-β X (Y ++ Z)) (++-α Y Z X)
                       (ap (Y ++_) (++-β X Z)) (++-α Y X Z) (ap (_++ Z) (++-β X Y))
  ++-hexagon = ⬡∙∙→⬡ (++-hexagon∙∙ Y Z X)

  private
    module H = Hexagon ++-hexagon

  ++-⬡₌ : (X ++ Y) ++ Z ≡ Y ++ (Z ++ X)
  ++-⬡₌ = H.⬡₌

  ++-⬡₁ : Square (sym (++-α X Y Z)) (++-α Y Z X) (++-β X (Y ++ Z)) ++-⬡₌
  ++-⬡₁ = H.⬡₁

  ++-⬡₂ : Square (ap (_++ Z) (++-β X Y)) (ap (Y ++_) (sym (++-β X Z))) ++-⬡₌ (++-α Y X Z)
  ++-⬡₂ = H.⬡₂

module _ (X Y : SList A) where

  ++-β² : ++-β X Y ≡ sym (++-β Y X)
  ++-β² = □-uniq₁ (++-β-β⊳ Y X) (□-symᵢ (++-β-β⊳ X Y) □∙₃⬭ sym (β⊳² X Y nil))
