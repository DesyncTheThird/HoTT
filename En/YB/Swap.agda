module En.YB.Swap where

open import En.Prelude
open import En.SList.Base
open import En.YB.Base hiding ( _⊳_ )

module Swap {ℓ ℓ'} {A : Type ℓ} {C : Type ℓ'} (Act : YBAct A C) where

  open YBAct Act
  open YBAct⊳ Act

  σ⊳∷ : (x y : A) {v u : C} → x ▸ v ≡ u → x ▸ y ▸ v ≡ y ▸ u
  σ⊳∷ x y {v} p = σ x y v ∙ ap (y ▸_) p

  --                    b₁ ──y ▸ σ x z (ys ⊳ w)───→ c₂ ────────y ▸ z ▸ p─────────→ g₆
  --                    ↑                           │                              │
  -- σ x y (z ▸ ys ⊳ w) │                           │ σ y z (x ▸ ys ⊳ w)     □     │ σ y z (ys ⊳ (x ▸ w))
  --                    │                           ↓                              ↓
  --                    a₀            ⬡             d₃ ────────z ▸ y ▸ p─────────→ h₇
  --                    │                           ↑
  -- x ▸ σ y z (ys ⊳ w) │                           │ z ▸ σ x y (ys ⊳ w)
  --                    ↓                           │
  --                    f₅ ──σ x z (y ▸ ys ⊳ w)───→ e₄
  --
  --                     b₁' ───────────────────────────────────────────────────σ y z (ys ⊳ (x ▸ w))───────────────────────────────────────────────────→ c₂'
  --                     ↑  \                                                                                                                           /↑
  --                     │   \                                                                                                                         / │
  --                     │    \                                                          □                                                            /  │
  --                     │     \                                                                                                                     /   │
  --                     │      \                                                                                                                   /    │
  --                     │       \                                                                                                                 /     │
  --                     │        b₁ ───────────────────────────────────────────σ y z (ys ⊳ (x ▸ w))───────────────────────────────────────────→ c₂      │
  --                     │        ↑                                                                                                              ↑       │
  -- σ⊳∷ x y (σ⊳∷ x z p) │   □    │ σ x y (z ▸ ys ⊳ w) ∙ y ▸ σ x z (ys ⊳ w) ∙ y ▸ z ▸ p  □   σ x z (y ▸ ys ⊳ w) ∙ z ▸ σ x y (ys ⊳ w) ∙ z ▸ y ▸ p │   □   │ σ⊳∷ x z (σ⊳∷ x y p)
  --                     │        │                                                                                                              │       │
  --                     │        a₀ ────────────────────────────────────────────x ▸ σ y z (ys ⊳ w)────────────────────────────────────────────→ d₃      │
  --                     │       /                                                                                                                 \     │
  --                     │      /                                                                                                                   \    │
  --                     │     /                                                         □                                                           \   │
  --                     │    /                                                                                                                       \  │
  --                     │   /                                                                                                                         \ │
  --                     │  /                                                                                                                           \│
  --                     a₀' ────────────────────────────────────────────────────x ▸ σ y z (ys ⊳ w)────────────────────────────────────────────────────→ d₃'
  --
  σ⊳-swap : (x y z : A) {ys : SList A} {w : C} (p : x ▸ ys ⊳ w ≡ ys ⊳ (x ▸ w))
    → Square (σ⊳∷ x y (σ⊳∷ x z p)) (σ⊳∷ x z (σ⊳∷ x y p))
             (ap (x ▸_) (σ y z (ys ⊳ w))) (σ y z (ys ⊳ (x ▸ w)))
  σ⊳-swap x y z {ys} {w} p =
    □-slide (□worm (⬭→⬭₀₀₁₁ (ap (σ x y (z ▸ ys ⊳ w) ∙_) (ap-∙ (y ▸_) (σ x z _) (ap (z ▸_) p))))
                   (⬭refl₀₀₁₁ (σ y z _))
                   (⬭→⬭₀₀₁₁ (ap (σ x z _ ∙_) (ap-∙ (z ▸_) (σ x y _) (ap (y ▸_) p))))
                   (⬭refl₀₀₁₁ (ap (x ▸_) (σ y z _))))
            (yb x y z (ys ⊳ w) ⬡₂□ homotopyNaturalSq (σ y z) p)

  opaque
    σ⊳ : (x : A) (ys : SList A) (w : C) → x ▸ ys ⊳ w ≡ ys ⊳ (x ▸ w)
    σ⊳ x ys w =
      SListRecPaths.rec (λ ys → x ▸ ys ⊳ w) (λ ys → ys ⊳ (x ▸ w))
        refl
        (λ y {ys} → σ⊳∷ x y)
        (λ y z {ys} → σ⊳-swap x y z {ys})
        isGpd
        ys

  opaque
    unfolding σ⊳

    σ⊳-nil : (x : A) (w : C) → σ⊳ x nil w ≡ refl
    σ⊳-nil x w = refl

    σ⊳-cons : (x z : A) (zs : SList A) (w : C)
      → σ⊳ x (z :: zs) w ≡ σ⊳∷ x z (σ⊳ x zs w)
    σ⊳-cons x z zs w = refl

    σ⊳-[-] : (x y : A) (w : C) → σ⊳ x (y :: nil) w ≡ σ x y w
    σ⊳-[-] x y w = sym (rUnit (σ x y w))

  σ⊳-nat : (x : A) (ys : SList A) {w w' : C} (p : w ≡ w')
    → Square (σ⊳ x ys w) (σ⊳ x ys w')
             (ap (λ v → x ▸ ys ⊳ v) p) (ap (λ v → ys ⊳ (x ▸ v)) p)
  σ⊳-nat x ys p i j = σ⊳ x ys (p i) j

  σ²-fill : (a b : A) {v u : C} (q : a ▸ v ≡ u)
    → Triangle₀₁₂₂ (σ b a v) (σ⊳∷ a b q) (ap (b ▸_) q)
  σ²-fill a b {v} q = □→□₀₁₃₃ (□≡ refl (sym (σ² a b v)) refl refl (sym-fill₀₁₀₂ (σ b a v) (ap (b ▸_) q)))

  opaque
    σ⊳-cons-□ : (a b z : A) (ys : SList A) (w : C)
      → ⬠₀₃₂₁ (ap (λ v → z ▸ a ▸ v) (σ⊳ b ys w)) (σ z a (ys ⊳ (b ▸ w)))
              (ap (a ▸_) (σ⊳∷ b z (σ⊳ b ys w))) (ap (a ▸_) (σ z b (ys ⊳ w))) (σ z a (b ▸ ys ⊳ w))
    σ⊳-cons-□ a b z ys w =
      let S : Square (σ z a (b ▸ ys ⊳ w)) (σ z a (ys ⊳ b ▸ w)) (ap (λ v → z ▸ a ▸ v) (σ⊳ b ys w)) (ap (λ v → a ▸ z ▸ v) (σ⊳ b ys w))
          S = homotopyNaturalSq' (σ z a) (σ⊳ b ys w)
          T : Triangle₀₁₂₂ (σ z b (ys ⊳ w)) (σ⊳∷ b z (σ⊳ b ys w)) (ap (z ▸_) (σ⊳ b ys w))
          T = σ²-fill b z (σ⊳ b ys w)
          R : Triangle₀₁₂₂ (ap (a ▸_) (σ z b (ys ⊳ w))) (ap (a ▸_) (σ⊳∷ b z (σ⊳ b ys w))) (ap (λ v → a ▸ z ▸ v) (σ⊳ b ys w))
          R i = ap (a ▸_) (T i)
          V : Hexagon₀₂₃₅ (σ z a (b ▸ ys ⊳ w)) (ap (a ▸_) (σ z b (ys ⊳ w))) (ap (a ▸_) (σ⊳∷ b z (σ⊳ b ys w))) refl (σ z a (ys ⊳ b ▸ w)) (ap (λ v → z ▸ a ▸ v) (σ⊳ b ys w))
          V = S □∙₁□ R
          W : ⬠₀₃₂₁ (ap (λ v → z ▸ a ▸ v) (σ⊳ b ys w)) (σ z a (ys ⊳ (b ▸ w)))
                    (ap (a ▸_) (σ⊳∷ b z (σ⊳ b ys w))) (ap (a ▸_) (σ z b (ys ⊳ w))) (σ z a (b ▸ ys ⊳ w))
          W = □≡ refl refl (sym (rUnit (σ z a (ys ⊳ b ▸ w)))) refl V
      in W

  module _ (x y z : A) (ys : SList A) (w : C) where

    opaque
      unfolding σ⊳

      yb⊳-step-worm-□₀ : ⬠₀₃₂₁ (ap (λ v → z ▸ x ▸ v) (σ⊳ y ys w)) (σ z x (ys ⊳ (y ▸ w)))
                               (ap (x ▸_) (σ⊳ y (z :: ys) w)) (ap (x ▸_) (σ z y (ys ⊳ w))) (σ z x (y ▸ ys ⊳ w))
      yb⊳-step-worm-□₀ = σ⊳-cons-□ x y z ys w

      yb⊳-step-worm-□₁ : Triangle₀₁₂₂ (σ z x (ys ⊳ (y ▸ w))) (σ⊳∷ x z (σ⊳ x ys (y ▸ w)))
                                       (ap (z ▸_) (σ⊳ x ys (y ▸ w)))
      yb⊳-step-worm-□₁ = σ²-fill x z (σ⊳ x ys (y ▸ w))

      yb⊳-step-worm-□₂ : Bigon₀₀₁₁ (ap ((z :: ys) ⊳_) (σ x y w)) (ap ((z :: ys) ⊳_) (σ x y w))
      yb⊳-step-worm-□₂ = ⬭refl₀₀₁₁ (ap ((z :: ys) ⊳_) (σ x y w))

      yb⊳-step-worm-□₃ : Triangle₀₁₂₂ (σ z y (ys ⊳ (x ▸ w))) (σ⊳∷ y z (σ⊳ y ys (x ▸ w)))
                                       (ap (z ▸_) (σ⊳ y ys (x ▸ w)))
      yb⊳-step-worm-□₃ = σ²-fill y z (σ⊳ y ys (x ▸ w))

      yb⊳-step-worm-□₄ : ⬠₀₃₂₁ (ap (λ v → z ▸ y ▸ v) (σ⊳ x ys w)) (σ z y (ys ⊳ (x ▸ w)))
                               (ap (y ▸_) (σ⊳ x (z :: ys) w)) (ap (y ▸_) (σ z x (ys ⊳ w))) (σ z y (x ▸ ys ⊳ w))
      yb⊳-step-worm-□₄ = σ⊳-cons-□ y x z ys w

      yb⊳-step-worm-□₅ : Hexagon₀₂₃₅ (σ z x (y ▸ ys ⊳ w)) (ap (x ▸_) (σ z y (ys ⊳ w))) (σ x y (z ▸ ys ⊳ w))
                                     (ap (y ▸_) (σ z x (ys ⊳ w))) (σ z y (x ▸ ys ⊳ w)) (ap (z ▸_) (σ x y (ys ⊳ w)))
      yb⊳-step-worm-□₅ = ⬡∙→⬡₀₂₃₅ (⬡→⬡∙ (yb z x y (ys ⊳ w)))

      --                       b₁' ────────────────────────────────────────σ⊳ x (z :: ys) (y ▸ w)─────────────────────────────────────────→ c₂'
      --                       ↑  ^                                                                                                        /│
      --                       │   \                                                                                                      / │
      --                       │    \                                                                                                    /  │
      --                       │     \                                                                                                  /   │
      --                       │      e₁                                              □                                                /    │
      --                       │       \                                                                                              /     │
      --  x ▸ σ⊳ y (z :: ys) w │        \                                                                                            /      │ (z :: ys) ⊳ σ x y w
      --                       │         \                                                                                          /       │
      --                       │     □    \                                                                                        /  □     │
      --                       │           b₁ ───────────────────────────────z ▸ σ⊳ x ys (y ▸ w)───────────────────────────────→ c₂         │
      --                       │           ↑                                                                                     │          │
      --                       │           │ z ▸ x ▸ σ⊳ y ys w                                               (z :: ys) ⊳ σ x y w │          │
      --                       │           │                                                                                     ↓          ↓
      --                       a₀' ─e₀⁻¹─→ a₀                                                                                    d₃ ═══════ d₃'
      --                       │           │                                                                                     ↑          ↑
      --                       │           │ z ▸ σ x y (ys ⊳ w)                                              z ▸ σ⊳ y ys (x ▸ w) │          │
      --                       │           ↓                                                                                     │          │
      --                       │     □     f₅ ────────────────────────────────z ▸ y ▸ σ⊳ x ys w────────────────────────────────→ e₄   □     │
      --                       │          /                                                                                        \        │
      --                       │         /                                                                                          \       │
      -- σ x y ((z :: ys) ⊳ w) │        /                                                                                            \      │ σ⊳ y (z :: ys) (x ▸ w)
      --                       │       /                                                                                              \     │
      --                       │      e₅                                              □                                                e₄   │
      --                       │     /                                                                                                  \   │
      --                       │    /                                                                                                    \  │
      --                       │   /                                                                                                      \ │
      --                       ↓  v                                                                                                        v│
      --                       f₅' ─────────────────────────────────────────y ▸ σ⊳ x (z :: ys) w──────────────────────────────────────────→ e₄'
      --
      yb⊳-step-worm : ⬡Wormhole
        (ap (λ v → z ▸ x ▸ v) (σ⊳ y ys w))
        (ap (z ▸_) (σ⊳ x ys (y ▸ w)))
        (ap ((z :: ys) ⊳_) (σ x y w))
        (ap (z ▸_) (σ⊳ y ys (x ▸ w)))
        (ap (λ v → z ▸ y ▸ v) (σ⊳ x ys w))
        (ap (z ▸_) (σ x y (ys ⊳ w)))
        (ap (x ▸_) (σ⊳ y (z :: ys) w))
        (σ⊳ x (z :: ys) (y ▸ w))
        (ap ((z :: ys) ⊳_) (σ x y w))
        (σ⊳ y (z :: ys) (x ▸ w))
        (ap (y ▸_) (σ⊳ x (z :: ys) w))
        (σ x y ((z :: ys) ⊳ w))
      yb⊳-step-worm =
        ⬡worm yb⊳-step-worm-□₀ yb⊳-step-worm-□₁ yb⊳-step-worm-□₂ yb⊳-step-worm-□₃ yb⊳-step-worm-□₄ yb⊳-step-worm-□₅

  opaque
    unfolding σ⊳

    yb⊳-step : (x y z : A) {ys : SList A} (w : C)
             → Hexagon∙∙ (ap (x ▸_) (σ⊳ y ys w)) (σ⊳ x ys (y ▸ w)) (ap (ys ⊳_) (σ x y w))
                          (σ⊳ y ys (x ▸ w)) (ap (y ▸_) (σ⊳ x ys w)) (σ x y (ys ⊳ w))
             → Hexagon∙∙ (ap (x ▸_) (σ⊳ y (z :: ys) w)) (σ⊳ x (z :: ys) (y ▸ w)) (ap ((z :: ys) ⊳_) (σ x y w))
                         (σ⊳ y (z :: ys) (x ▸ w)) (ap (y ▸_) (σ⊳ x (z :: ys) w)) (σ x y ((z :: ys) ⊳ w))
    yb⊳-step x y z {ys} w H =
      ⬡∙→⬡∙∙ (⬡∙-slide (yb⊳-step-worm x y z ys w) (⬡→⬡∙ (⬡-ap (z ▸_) (⬡∙∙→⬡ H))))

    yb⊳∙∙ : (x y : A) (ys : SList A) (w : C)
      → Hexagon∙∙ (ap (x ▸_) (σ⊳ y ys w)) (σ⊳ x ys (y ▸ w)) (ap (ys ⊳_) (σ x y w))
          (σ⊳ y ys (x ▸ w)) (ap (y ▸_) (σ⊳ x ys w)) (σ x y (ys ⊳ w))
    yb⊳∙∙ x y ys w = SListRec2Paths.rec
      (λ ys → x ▸ y ▸ ys ⊳ w)
      (λ ys → ys ⊳ (y ▸ x ▸ w))
      (λ ys → ap (x ▸_) (σ⊳ y ys w) ∙∙ σ⊳ x ys (y ▸ w) ∙∙ ap (ys ⊳_) (σ x y w))
      (λ ys → σ x y (ys ⊳ w) ∙∙ ap (y ▸_) (σ⊳ x ys w) ∙∙ σ⊳ y ys (x ▸ w))
      (⬡refl₀₀₀₁₁₁ (σ x y w))
      (λ z {ys} p → yb⊳-step x y z {ys} w p)
      isGpd
      ys

  yb⊳ : (x y : A) (ys : SList A) (w : C)
    → Hexagon (ap (x ▸_) (σ⊳ y ys w)) (σ⊳ x ys (y ▸ w)) (ap (ys ⊳_) (σ x y w))
        (σ⊳ y ys (x ▸ w)) (ap (y ▸_) (σ⊳ x ys w)) (σ x y (ys ⊳ w))
  yb⊳ x y ys w = ⬡∙∙→⬡ (yb⊳∙∙ x y ys w)

open Swap public
