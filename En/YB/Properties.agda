module En.YB.Properties where

open import En.Prelude
open import En.SList.Base
open import En.YB.Base hiding ( _⊳_ )

module YBActProperties {ℓ ℓ'} {A : Type ℓ} {C : Type ℓ'} (Act : YBAct A C) where

  open YBAct Act
  open YBActBase Act

  σσ : (x y : A) (w : C) → σ x y w ∙ σ y x w ≡ refl
  σσ x y w = ap (σ x y w ∙_) (σ² y x w) ∙ rCancel (σ x y w)

  σ⊳∷ : (x y : A) {ys : SList A} {w : C}
    → x ▸ ys ⊳ w ≡ ys ⊳ (x ▸ w) → x ▸ y ▸ ys ⊳ w ≡ y ▸ ys ⊳ (x ▸ w)
  σ⊳∷ x y {ys} {w} p = σ x y (ys ⊳ w) ∙ ap (y ▸_) p

  -- a = ys ⊳ w, b = ys ⊳ (x ▸ w)
  --
  -- xyz·a ──σxyz·a──> yxz·a ──yσxz·a──> yzx·a ──yzp──> yz·b
  --   │                                   │             │
  -- xσyz·a              yb             σyzx·a   nat   σyz·b
  --   ↓                                   ↓             ↓
  -- xzy·a ──σxzy·a──> zxy·a ──zσxy·a──> zyx·a ──zyp──> zy·b

  -- https://q.uiver.app/#q=WzAsOCxbMCwyLCJ4IFxcYmxhY2t0cmlhbmdsZXJpZ2h0IHkgXFxibGFja3RyaWFuZ2xlcmlnaHQgeiBcXGJsYWNrdHJpYW5nbGVyaWdodCBBIl0sWzEsMSwieSBcXGJsYWNrdHJpYW5nbGVyaWdodCB4IFxcYmxhY2t0cmlhbmdsZXJpZ2h0IHogXFxibGFja3RyaWFuZ2xlcmlnaHQgQSJdLFszLDEsInkgXFxibGFja3RyaWFuZ2xlcmlnaHQgeiBcXGJsYWNrdHJpYW5nbGVyaWdodCB4IFxcYmxhY2t0cmlhbmdsZXJpZ2h0IEEiXSxbNCwyLCJ6IFxcYmxhY2t0cmlhbmdsZXJpZ2h0IHkgXFxibGFja3RyaWFuZ2xlcmlnaHQgeCBcXGJsYWNrdHJpYW5nbGVyaWdodCBBIl0sWzEsMywieCBcXGJsYWNrdHJpYW5nbGVyaWdodCB6IFxcYmxhY2t0cmlhbmdsZXJpZ2h0IHkgXFxibGFja3RyaWFuZ2xlcmlnaHQgQSJdLFszLDMsInogXFxibGFja3RyaWFuZ2xlcmlnaHQgeCBcXGJsYWNrdHJpYW5nbGVyaWdodCB5IFxcYmxhY2t0cmlhbmdsZXJpZ2h0IEEiXSxbNCwwLCJ5IFxcYmxhY2t0cmlhbmdsZXJpZ2h0IHogXFxibGFja3RyaWFuZ2xlcmlnaHQgQiJdLFs1LDEsInogXFxibGFja3RyaWFuZ2xlcmlnaHQgeSBcXGJsYWNrdHJpYW5nbGVyaWdodCBCIl0sWzAsMV0sWzEsMl0sWzIsM10sWzAsNF0sWzQsNV0sWzUsM10sWzIsNl0sWzMsN10sWzYsN10sWzksMTIsIiIsMCx7InNob3J0ZW4iOnsic291cmNlIjoyMCwidGFyZ2V0IjoyMH19XSxbMTQsMTUsIiIsMix7InNob3J0ZW4iOnsic291cmNlIjoyMCwidGFyZ2V0IjoyMH19XV0=

  σ⊳-swap : (x y z : A) {ys : SList A} {w : C} (p : x ▸ ys ⊳ w ≡ ys ⊳ (x ▸ w))
    → Square (σ⊳∷ x y {z :: ys} (σ⊳∷ x z {ys} p)) (σ⊳∷ x z {y :: ys} (σ⊳∷ x y {ys} p))
             (ap (x ▸_) (σ y z (ys ⊳ w))) (σ y z (ys ⊳ (x ▸ w)))
  σ⊳-swap x y z {ys} {w} p =
    flipSquare (□-slide (□worm (⬭refl₀₁₁₀ (ap (x ▸_) (σ y z _)))
                               (ap (σ x z _ ∙_) (sym (ap-∙ (z ▸_) (σ x y _) (ap (y ▸_) p) )))
                               (⬭refl₀₁₁₀ (σ y z _))
                               (ap (σ x y (z ▸ ys ⊳ w) ∙_) (sym (ap-∙ (y ▸_) (σ x z _) (ap (z ▸_) p)))))
                        (yb x y z (ys ⊳ w) ⬡₂□ homotopyNaturalSq' (σ y z) p))

  opaque
    σ⊳ : (x : A) (ys : SList A) (w : C) → x ▸ ys ⊳ w ≡ ys ⊳ (x ▸ w)
    σ⊳ x ys w =
      SListRecPaths.rec (λ ys → x ▸ ys ⊳ w) (λ ys → ys ⊳ (x ▸ w))
        refl
        (λ y {ys} → σ⊳∷ x y {ys})
        (λ y z {ys} → σ⊳-swap x y z {ys})
        isGpd
        ys

  opaque
    unfolding σ⊳

    σ⊳-nil : (x : A) (w : C) → σ⊳ x nil w ≡ refl
    σ⊳-nil x w = refl

    σ⊳-cons : (x z : A) (zs : SList A) (w : C)
      → σ⊳ x (z :: zs) w ≡ σ x z (zs ⊳ w) ∙ ap (z ▸_) (σ⊳ x zs w)
    σ⊳-cons x z zs w = refl

    σ⊳-[-] : (x y : A) (w : C) → σ⊳ x (y :: nil) w ≡ σ x y w
    σ⊳-[-] x y w = sym (rUnit (σ x y w))

  σ⊳-nat : (x : A) (ys : SList A) {w w' : C} (p : w ≡ w')
    → Square (σ⊳ x ys w) (σ⊳ x ys w')
             (ap (λ v → x ▸ ys ⊳ v) p) (ap (λ v → ys ⊳ (x ▸ v)) p)
  σ⊳-nat x ys p i j = σ⊳ x ys (p i) j

  -- module _ (x y : A) (w : C) (z : A) (zs : SList A) where
  --   opaque
  --     private
  --       S : Square
  --           (σ z x (zs ⊳ (y ▸ w)))
  --           refl
  --           (ap (z ▸_) (σ⊳ x zs (y ▸ w)))
  --           (σ⊳ x (z :: zs) (y ▸ w))
  --       S = compPath→Square (sym (rUnit (ap (z ▸_) (σ⊳ x zs (y ▸ w))))
  --           ∙ lUnit (ap (z ▸_) (σ⊳ x zs (y ▸ w)))
  --           ∙ ap (_∙ ap (z ▸_) (σ⊳ x zs (y ▸ w))) (sym (σσ z x (zs ⊳ (y ▸ w))))
  --           ∙ sym (assoc (σ z x (zs ⊳ (y ▸ w))) (σ x z (zs ⊳ (y ▸ w))) (ap (z ▸_) (σ⊳ x zs (y ▸ w))))
  --           ∙ ap (σ z x (zs ⊳ (y ▸ w)) ∙_) (sym (σ⊳-cons x z zs (y ▸ w))))
  --       T : Square
  --           (σ z x (y ▸ zs ⊳ w))
  --           (σ z x (zs ⊳ (y ▸ w)))
  --           (ap (λ a → z ▸ x ▸ a) (σ⊳ y zs w))
  --           (ap (λ a → x ▸ z ▸ a) (σ⊳ y zs w))
  --       T = homotopyNaturalSq (σ z x) (σ⊳ y zs w)
  --       U : Square
  --           (ap (x ▸_) (σ z y (zs ⊳ w)))
  --           refl
  --           (ap (λ a → x ▸ z ▸ a) (σ⊳ y zs w))
  --           (ap (x ▸_) (σ⊳ y (z :: zs) w))
  --       U = compPath→Square (sym (rUnit (ap (λ a → x ▸ z ▸ a) (σ⊳ y zs w)))
  --           ∙ ap (ap (x ▸_)) (lUnit _
  --             ∙ ap (_∙ ap (z ▸_) (σ⊳ y zs w)) (sym (σσ z y (zs ⊳ w)))
  --             ∙ sym (assoc (σ z y (zs ⊳ w)) (σ y z (zs ⊳ w)) (ap (z ▸_) (σ⊳ y zs w)))
  --             ∙ ap (σ z y (zs ⊳ w) ∙_) (sym (σ⊳-cons y z zs w)))
  --           ∙ ap-∙ (x ▸_) (σ z y (zs ⊳ w)) (σ⊳ y (z :: zs) w))
  --       S' : Square
  --           (σ z y (zs ⊳ (x ▸ w)))
  --           refl
  --           (ap (z ▸_) (σ⊳ y zs (x ▸ w)))
  --           (σ⊳ y (z :: zs) (x ▸ w))
  --       S' = compPath→Square (sym (rUnit (ap (z ▸_) (σ⊳ y zs (x ▸ w))))
  --           ∙ lUnit (ap (z ▸_) (σ⊳ y zs (x ▸ w)))
  --           ∙ ap (_∙ ap (z ▸_) (σ⊳ y zs (x ▸ w))) (sym (σσ z y (zs ⊳ (x ▸ w))))
  --           ∙ sym (assoc (σ z y (zs ⊳ (x ▸ w))) (σ y z (zs ⊳ (x ▸ w))) (ap (z ▸_) (σ⊳ y zs (x ▸ w))))
  --           ∙ ap (σ z y (zs ⊳ (x ▸ w)) ∙_) (sym (σ⊳-cons y z zs (x ▸ w))))
  --       T' : Square
  --           (σ z y (x ▸ zs ⊳ w))
  --           (σ z y (zs ⊳ (x ▸ w)))
  --           (ap (λ a → z ▸ y ▸ a) (σ⊳ x zs w))
  --           (ap (λ a → y ▸ z ▸ a) (σ⊳ x zs w))
  --       T' = homotopyNaturalSq (σ z y) (σ⊳ x zs w)
  --       U' : Square
  --           (ap (y ▸_) (σ z x (zs ⊳ w)))
  --           refl
  --           (ap (λ a → y ▸ z ▸ a) (σ⊳ x zs w))
  --           (ap (y ▸_) (σ⊳ x (z :: zs) w))
  --       U' = compPath→Square (sym (rUnit (ap (λ a → y ▸ z ▸ a) (σ⊳ x zs w)))
  --           ∙ ap (ap (y ▸_)) (lUnit _
  --             ∙ ap (_∙ ap (z ▸_) (σ⊳ x zs w)) (sym (σσ z x (zs ⊳ w)))
  --             ∙ sym (assoc (σ z x (zs ⊳ w)) (σ x z (zs ⊳ w)) (ap (z ▸_) (σ⊳ x zs w)))
  --             ∙ ap (σ z x (zs ⊳ w) ∙_) (sym (σ⊳-cons x z zs w)))
  --           ∙ ap-∙ (y ▸_) (σ z x (zs ⊳ w)) (σ⊳ x (z :: zs) w))
  --       V : Hexagon (sym (ap (z ▸_) (σ x y (zs ⊳ w)))) (σ z x (y ▸ zs ⊳ w)) (ap (x ▸_) (σ z y (zs ⊳ w)))
  --             (σ z y (x ▸ zs ⊳ w)) (ap (y ▸_) (σ z x (zs ⊳ w))) (sym (σ x y (z ▸ zs ⊳ w)))
  --       V = HexagonRotate⁻ (yb z x y (zs ⊳ w))
  --       down : Square
  --              (σ z x (y ▸ zs ⊳ w) ∙ ap (x ▸_) (σ z y (zs ⊳ w)))
  --              (σ z y (x ▸ zs ⊳ w) ∙ ap (y ▸_) (σ z x (zs ⊳ w)))
  --              (ap (z ▸_) (σ x y (zs ⊳ w)))
  --              (σ x y (z ▸ zs ⊳ w))
  --       down = flipSquare (HexagonAssoc⁻ (Hexagon→Square V))
  --       left : Square
  --              (σ z x (y ▸ zs ⊳ w) ∙ ap (x ▸_) (σ z y (zs ⊳ w)))
  --              refl
  --              (ap (λ a → z ▸ x ▸ a) (σ⊳ y zs w) ∙ ap (z ▸_) (σ⊳ x zs (y ▸ w)))
  --              (ap (x ▸_) (σ⊳ y (z :: zs) w) ∙ σ⊳ x (z :: zs) (y ▸ w))
  --       left = tpt (λ a → Square
  --                     (σ z x (y ▸ zs ⊳ w) ∙ ap (x ▸_) (σ z y (zs ⊳ w)))
  --                     a
  --                     (ap (λ a → z ▸ x ▸ a) (σ⊳ y zs w) ∙ ap (z ▸_) (σ⊳ x zs (y ▸ w)))
  --                     (ap (x ▸_) (σ⊳ y (z :: zs) w) ∙ σ⊳ x (z :: zs) (y ▸ w)))
  --                  (sym (lUnit refl))
  --                  ((T ∙v S) ∙h (U ∙v (λ i j → σ⊳ x (z :: zs) (y ▸ w) i)))
  --       right : Square
  --               (σ z y (x ▸ zs ⊳ w) ∙ ap (y ▸_) (σ z x (zs ⊳ w)))
  --               refl
  --               (ap (λ a → z ▸ y ▸ a) (σ⊳ x zs w) ∙ ap (z ▸_) (σ⊳ y zs (x ▸ w)))
  --               (ap (y ▸_) (σ⊳ x (z :: zs) w) ∙ σ⊳ y (z :: zs) (x ▸ w))
  --       right = tpt (λ a → Square
  --                      (σ z y (x ▸ zs ⊳ w) ∙ ap (y ▸_) (σ z x (zs ⊳ w)))
  --                      a
  --                      (ap (λ a → z ▸ y ▸ a) (σ⊳ x zs w) ∙ ap (z ▸_) (σ⊳ y zs (x ▸ w)))
  --                      (ap (y ▸_) (σ⊳ x (z :: zs) w) ∙ σ⊳ y (z :: zs) (x ▸ w)))
  --                   (sym (lUnit refl))
  --                   ((T' ∙v S') ∙h (U' ∙v (λ i j → σ⊳ y (z :: zs) (x ▸ w) i)))

  --     yb⊳-step : (p : (ap (x ▸_) (σ⊳ y zs w) ∙∙ σ⊳ x zs (y ▸ w) ∙∙ ap (zs ⊳_) (σ x y w))
  --           ≡ (σ x y (zs ⊳ w) ∙∙ ap (y ▸_) (σ⊳ x zs w) ∙∙ σ⊳ y zs (x ▸ w)))
  --       → Square
  --         (ap (x ▸_) (σ⊳ y (z :: zs) w) ∙ σ⊳ x (z :: zs) (y ▸ w))
  --         (ap (y ▸_) (σ⊳ x (z :: zs) w) ∙ σ⊳ y (z :: zs) (x ▸ w))
  --         (σ x y (z ▸ zs ⊳ w))
  --         (ap ((z :: zs) ⊳_) (σ x y w))
  --     yb⊳-step p i j =
  --       let P = sym (ap-∙∙ (z ▸_) (ap (x ▸_) (σ⊳ y zs w)) (σ⊳ x zs (y ▸ w)) (ap (zs ⊳_) (σ x y w)))
  --             ∙ ap (ap (z ▸_)) p
  --             ∙ ap-∙∙ (z ▸_) (σ x y (zs ⊳ w)) (ap (y ▸_) (σ⊳ x zs w)) (σ⊳ y zs (x ▸ w))
  --       in hcomp (λ k → λ
  --             { (i = i0) → left j k
  --             ; (i = i1) → right j k
  --             ; (j = i0) → down i k
  --             ; (j = i1) → ap ((z :: zs) ⊳_) (σ x y w) i
  --             })
  --           (compPath→Square (lUnit _ ∙ Square→compPath (Hexagon∙∙→Hexagon∙ P) ∙ sym (rUnit _) ∙ assoc _ _ _) i j)

  module _ (x y z : A) (ys : SList A) (w : C) where
    opaque
      unfolding σ⊳

      yb⊳-step-worm-□₀ : Square (ap (λ v → z ▸ x ▸ v) (σ⊳ y ys w)) (ap (x ▸_) (σ⊳ y (z :: ys) w)) (σ z x (y ▸ ys ⊳ w) ∙ ap (x ▸_) (σ z y (ys ⊳ w))) (σ z x (ys ⊳ y ▸ w))
      yb⊳-step-worm-□₀ = sorry

      yb⊳-step-worm-□₁ : Square (ap (z ▸_) (σ⊳ x ys (y ▸ w))) (σ x z (ys ⊳ y ▸ w) ∙ ap (z ▸_) (σ⊳ x ys (y ▸ w))) (σ z x (ys ⊳ y ▸ w)) refl
      yb⊳-step-worm-□₁ = flipSquare (□→□₀₁₃₃ (□≡ refl (sym (σ² x z (ys ⊳ y ▸ w))) refl refl (sym-fill₀₁₀₂ (σ z x (ys ⊳ y ▸ w)) (ap (z ▸_) (σ⊳ x ys (y ▸ w))))))

      yb⊳-step-worm-□₂ : Square (ap (z :: ys ⊳_) (σ x y w)) (ap ((z :: ys) ⊳_) (σ x y w)) refl refl
      yb⊳-step-worm-□₂ = ⬭refl₀₁₁₀ (ap (z :: ys ⊳_) (σ x y w))

      yb⊳-step-worm-□₃ : Square (ap (z ▸_) (σ⊳ y ys (x ▸ w))) (σ y z (ys ⊳ x ▸ w) ∙ ap (z ▸_) (σ⊳ y ys (x ▸ w))) (σ z y (ys ⊳ x ▸ w)) refl
      yb⊳-step-worm-□₃ = flipSquare (□→□₀₁₃₃ (□≡ refl (sym (σ² y z (ys ⊳ x ▸ w))) refl refl (sym-fill₀₁₀₂ (σ z y (ys ⊳ x ▸ w)) (ap (z ▸_) (σ⊳ y ys (x ▸ w))))))

      yb⊳-step-worm : ⬡Wormhole
        (ap (λ v → z ▸ x ▸ v) (σ⊳ y ys w))
        (ap (z ▸_) (σ⊳ x ys (y ▸ w)))
        (ap ((z :: ys) ⊳_) (σ x y w))
        (ap (z ▸_) (σ⊳ y ys (x ▸ w)))
        (ap (λ v → z ▸ (y ▸ v)) (σ⊳ x ys w))
        (ap (z ▸_) (σ x y (ys ⊳ w)))
        (ap (x ▸_) (σ⊳ y (z :: ys) w))
        (σ⊳ x (z :: ys) (y ▸ w))
        (ap (z :: ys ⊳_) (σ x y w))
        (σ⊳ y (z :: ys) (x ▸ w))
        (ap (y ▸_) (σ⊳ x (z :: ys) w))
        (σ x y (z :: ys ⊳ w))
      yb⊳-step-worm =
        ⬡worm yb⊳-step-worm-□₀ yb⊳-step-worm-□₁ yb⊳-step-worm-□₂ yb⊳-step-worm-□₃ sorry sorry


  opaque
    unfolding σ⊳

    yb⊳-step : (x y z : A) {ys : SList A} (w : C)
             → Hexagon∙∙ (ap (x ▸_) (σ⊳ y ys w)) (σ⊳ x ys (y ▸ w)) (ap (ys ⊳_) (σ x y w))
                          (σ⊳ y ys (x ▸ w)) (ap (y ▸_) (σ⊳ x ys w)) (σ x y (ys ⊳ w))
             → Hexagon∙∙ (ap (x ▸_) (σ⊳ y (z :: ys) w)) (σ⊳ x (z :: ys) (y ▸ w)) (ap (z :: ys ⊳_) (σ x y w))
                         (σ⊳ y (z :: ys) (x ▸ w)) (ap (y ▸_) (σ⊳ x (z :: ys) w)) (σ x y (z :: ys ⊳ w))
    yb⊳-step x y z {ys} w H = sorry -- TODO: recursive step of YB hexagon construction

    yb⊳∙∙ : (x y : A) (ys : SList A) (w : C)
      → (ap (x ▸_) (σ⊳ y ys w) ∙∙ σ⊳ x ys (y ▸ w) ∙∙ ap (ys ⊳_) (σ x y w))
      ≡ (σ x y (ys ⊳ w) ∙∙ ap (y ▸_) (σ⊳ x ys w) ∙∙ σ⊳ y ys (x ▸ w))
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


open YBActProperties public
