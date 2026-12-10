module En.YB.SMG where

open import En.Prelude
import En.SMG as S
open import En.YB.Base using ( YBAct ; YBActHom ; -▸ ; -σ )

module _ {ℓ} {El : Type ℓ} (B* : S.SMG*Sq El) where

  private module B = S.SMG*Sq B*
  open B hiding ( ⬠₌ ; ⬠₁ ; ⬠₂ ; ⬡₌ ; ⬡₁ ; ⬡₂ )
  open Pentagon

  τ : (a V w : El) → a ⊗ (V ⊗ w) ≡ V ⊗ (a ⊗ w)
  τ a V w = sym (α a V w) ∙∙ ap (_⊗ w) (β a V) ∙∙ α V a w

  τ² : (a b w : El) → τ a b w ≡ sym (τ b a w)
  τ² a b w i = sym (α a b w) ∙∙ ap (_⊗ w) (β² a b i) ∙∙ α b a w

  private
    --         e₄ ──τxy(zw)───→ f₅
    --         ↑                ↑
    -- αxy(zw) │       □        │ αyx(zw)              b₁ ──τxy(zw)──→ c₂
    --         │                │                      ↑               ↑
    --         b₁ ───β⊗(zw)───→ c₂          ↦   ⬠₌xyzw │       □       │ ⬠₌yxzw
    --         ↑                ↑                      │               │
    -- α(xy)zw │       □        │ α(yx)zw              a₀ ──(β⊗z)⊗w──→ d₃
    --         │                │
    --         a₀ ──(β⊗z)⊗w───→ d₃
    --
    τ-⬠₌ : (x y z w : El)
      → Square (⬠ x y z w .⬠₌) (⬠ y x z w .⬠₌) (ap (λ X → (X ⊗ z) ⊗ w) (β x y)) (τ x y (z ⊗ w))
    τ-⬠₌ x y z w = □≡ (⬠₁∙ (⬠ x y z w)) refl (⬠₁∙ (⬠ y x z w)) refl
      (homotopyNaturalSq' (λ X → α X z w) (β x y)
        □∙₁□ ∙∙-fill₅₀₃₄ (sym (α x y (z ⊗ w))) (ap (_⊗ (z ⊗ w)) (β x y)) (sym (α y x (z ⊗ w))))

    --        b₁ ──y⊗αxzw⁻¹───→ c₂ ───y⊗(βxz⊗w)───→ f₅ ────y⊗αzxw─────→ h₇                              b₁ ────────y⊗τxzw────────→ c₂
    --        ↑                 ↑                   ↑                   ↑                               ↑                          ↑
    -- ⬠₌yxzw │        □        │ αy(xz)w     □     │ αy(zx)w     □     │ αy(zx)w ∙ y⊗αzxw   ↦   ⬠₌yxzw │            □             │ αy(zx)w ∙ y⊗αzxw
    --        │                 │                   │                   │                               │                          │
    --        a₀ ───αyxz⊗w────→ d₃ ───(y⊗βxz)⊗w───→ e₄ ════════════════ g₆                              a₀ ──αyxz⊗w ∙ (y⊗βxz)⊗w──→ d₃
    --
    τ-⬠₂ : (x y z w : El)
      → Square (⬠ y x z w .⬠₌) (α y (z ⊗ x) w ∙ ap (y ⊗_) (α z x w))
               (ap (_⊗ w) (α y x z) ∙ ap (λ X → (y ⊗ X) ⊗ w) (β x z)) (ap (y ⊗_) (τ x z w))
    τ-⬠₂ x y z w = □≡ refl (sym (ap-∙∙ (y ⊗_) _ _ _)) refl
      (doubleCompPath-elim' (ap (_⊗ w) (α y x z)) (ap (λ X → (y ⊗ X) ⊗ w) (β x z)) refl
        ∙ ap (ap (_⊗ w) (α y x z) ∙_) (sym (rUnit _)))
      (flipSquare (⬠ y x z w .⬠₂)
        □∙∙₂□ homotopyNaturalSq' (λ X → α y X w) (β x z)
        ∙∙₂□ compPath-filler (α y (z ⊗ x) w) (ap (y ⊗_) (α z x w)))

    --                  b₁' ──────────αyz(xw)⁻¹───────────→ c₂'
    --                  ↑  ^                               ^↑
    --                  │   αy(zx)w ∙ y⊗αzxw        α(yz)xw │
    --                  │    \            □              /  │
    --                  │     \                         /   │
    --                  │      \                       /    │
    --                  │       \                     /     │
    --                  │        b₁ ────r⁻¹⊗w─────→ c₂      │
    --                  │        ↑                  ↑       │
    -- τxy(zw) ∙ y⊗τxzw │   □    │ (u∙t∙s)⊗w  □     q⊗w  □  │ τx(yz)w
    --                  │        │                  │       │
    --                  │        a₀ ─────p⊗w──────→ d₃      │
    --                  │       /                     \     │
    --                  │      /                       \    │
    --                  │     /           □             \   │
    --                  │    /                           \  │
    --                  │   ⬠₌xyzw                  αx(yz)w │
    --                  │  v                               v│
    --                  a₀' ───────────x⊗αyzw⁻¹───────────→ d₃'
    --
    τ-⬠ : (x y z w : El)
      → ⬠₀₂₃₄ (τ x y (z ⊗ w)) (ap (y ⊗_) (τ x z w)) (α y z (x ⊗ w))
              (τ x (y ⊗ z) w) (ap (x ⊗_) (sym (α y z w)))
    τ-⬠ x y z w = □-slide (□worm S₀ S₁ S₂ S₃) (⬡→⬡₀₃₂₁ (⬡-ap (_⊗ w) (⬡ x y z)))
      where
        S₀ = τ-⬠₌ x y z w □∙₂□ τ-⬠₂ x y z w
        S₁ = □-symᵢ (⬠→⬠₀₁₂₄ (⬠ y z x w))
        S₂ = ∙∙-fill₅₀₃₄ (sym (α x (y ⊗ z) w)) (ap (_⊗ w) (β x (y ⊗ z))) (sym (α (y ⊗ z) x w))
        S₃ = flipSquare (⬠ x y z w .⬠₂)

  --                  b₁ ──αbc(aw)⁻¹───→ c₂ ────β⊗(aw)─────→ f₅ ────αcb(aw)────→ h₇
  --                  ↑                  ↑                   ↑                   ↑
  -- τab(cw) ∙ b⊗τacw │        □         │ τa(bc)w     □     │ τa(cb)w     □     │ τac(bw) ∙ c⊗τabw
  --                  │                  │                   │                   │
  --                  a₀ ───a⊗αbcw⁻¹───→ d₃ ────a⊗(β⊗w)────→ e₄ ────a⊗αcbw─────→ g₆
  --
  τ-⬡ : (a b c w : El)
    → Hexagon (τ a b (c ⊗ w)) (ap (b ⊗_) (τ a c w)) (τ b c (a ⊗ w))
        (ap (c ⊗_) (τ a b w)) (τ a c (b ⊗ w)) (ap (a ⊗_) (τ b c w))
  τ-⬡ a b c w =
    ⬡₀₂₃₅→⬡ (□≡ refl refl refl (sym (ap-∙∙ (a ⊗_) _ _ _))
      (τ-⬠ a b c w
        □∙∙₂□ homotopyNaturalSq' (λ X → τ a X w) (β b c)
        ∙∙₂□ □-symᵢ (τ-⬠ a c b w)))

  --                  b₁ ──αab(wc)⁻¹───→ c₂ ────β⊗(wc)─────→ f₅ ────αba(wc)────→ h₇
  --                  ↑                  ↑                   ↑                   ↑
  -- αa(bw)c ∙ a⊗αbwc │        □         │ α(ab)wc     □     │ α(ba)wc     □     │ αb(aw)c ∙ b⊗αawc
  --                  │                  │                   │                   │
  --                  a₀ ───αabw⊗c⁻¹───→ d₃ ────(β⊗w)⊗c────→ e₄ ────αbaw⊗c─────→ g₆
  --
  τ-nat⊗ : (a b w c : El)
    → Hexagon₀₂₃₅ (α a (b ⊗ w) c) (ap (a ⊗_) (α b w c)) (τ a b (w ⊗ c))
                  (ap (b ⊗_) (α a w c)) (α b (a ⊗ w) c) (ap (_⊗ c) (τ a b w))
  τ-nat⊗ a b w c =
    □≡ refl refl refl (sym (ap-∙∙ (_⊗ c) _ _ _))
      (□-symᵢ (⬠→⬠₀₁₂₄ (⬠ a b w c))
        □∙∙₂□ homotopyNaturalSq' (λ X → α X w c) (β a b)
        ∙∙₂□ ⬠→⬠₀₁₂₄ (⬠ b a w c))

  module _ {ℓ'} {A : Type ℓ'} where

    open YBAct

    SMGYBAct : (f : A → El) → YBAct A El
    SMGYBAct f ._▸_ x b = f x ⊗ b
    SMGYBAct f .σ x y w = τ (f x) (f y) w
    SMGYBAct f .σ² x y w = τ² (f x) (f y) w
    SMGYBAct f .yb x y z w = τ-⬡ (f x) (f y) (f z) w
    SMGYBAct f .isGpd = is-groupoid

  ⊗-hom : ∀ {ℓ'} {A : Type ℓ'} (f : A → El) (c : El) → YBActHom (SMGYBAct f) (SMGYBAct f) (_⊗ c)
  ⊗-hom f c .-▸ x w = α (f x) w c
  ⊗-hom f c .-σ x y w = τ-nat⊗ (f x) (f y) w c
