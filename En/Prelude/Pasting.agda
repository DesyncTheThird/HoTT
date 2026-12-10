module En.Prelude.Pasting where

open import En.Prelude.Hexagon public

private
  variable
    A : Type ℓ

module _ {a b c d : A} {p p' : a ≡ b} {q q' : b ≡ c} {r r' : d ≡ c} {s s' : a ≡ d} where

  opaque

    □≡ : Bigon p p' → Bigon q q' → Bigon r r' → Bigon s s' → Square p r s q → Square p' r' s' q'
    □≡ B₀ B₁ B₂ B₃ = □-slide (□worm (⬭→⬭₀₀₁₁ (⬭-flip B₀)) (⬭→⬭₀₀₁₁ (⬭-flip B₁))
                                   (⬭→⬭₀₀₁₁ (⬭-flip B₂)) (⬭→⬭₀₀₁₁ (⬭-flip B₃)))

    □∙≡ : Bigon p p' → Bigon q q' → Bigon r r' → Bigon s s' → Square∙ p q r s → Square∙ p' q' r' s'
    □∙≡ B₀ B₁ B₂ B₃ = □∙-slide (□worm (⬭→⬭₀₀₁₁ (⬭-flip B₀)) (⬭→⬭₀₀₁₁ (⬭-flip B₁))
                                     (⬭→⬭₀₀₁₁ (⬭-flip B₂)) (⬭→⬭₀₀₁₁ (⬭-flip B₃)))

module _ {a b : A} {p p' q q' : a ≡ b} where

  opaque

    ⬭≡ : Bigon p p' → Bigon q q' → Bigon p q → Bigon p' q'
    ⬭≡ B₀ B₁ = ⬭-slide (⬭worm (⬭→⬭₀₀₁₁ (⬭-flip B₀)) (⬭→⬭₀₀₁₁ (⬭-flip B₁)))

module _ {a b c d e f : A} {p p' : a ≡ b} {q q' : b ≡ c} {r r' : c ≡ d} {s s' : e ≡ d} {t t' : f ≡ e} {u u' : a ≡ f} where

  opaque

    ⬡∙≡ : Bigon p p' → Bigon q q' → Bigon r r' → Bigon s s' → Bigon t t' → Bigon u u'
      → Hexagon∙ p q r s t u → Hexagon∙ p' q' r' s' t' u'
    ⬡∙≡ B₀ B₁ B₂ B₃ B₄ B₅ = ⬡∙-slide (⬡worm (⬭→⬭₀₀₁₁ (⬭-flip B₀)) (⬭→⬭₀₀₁₁ (⬭-flip B₁)) (⬭→⬭₀₀₁₁ (⬭-flip B₂))
                                           (⬭→⬭₀₀₁₁ (⬭-flip B₃)) (⬭→⬭₀₀₁₁ (⬭-flip B₄)) (⬭→⬭₀₀₁₁ (⬭-flip B₅)))

module _ {a b c d : A} {p : a ≡ b} {q : b ≡ c} {r : d ≡ c} {s : a ≡ d} where

  infixl 25 _□∙₀⬭_ _□∙₁⬭_ _□∙₂⬭_ _□∙₃⬭_
  infixr 30 _□∙₁□_ _□∙₂□_

  -- f₅ ══════ b₁ ──q₁───→ c₂
  -- ↑         ↑           ↑
  -- p₀'  ⬭    p₀    □     r₂
  -- │         │           │
  -- e₄ ══════ a₀ ──s₃───→ d₃
  --
  _□∙₀⬭_ : {p' : a ≡ b} → Square p r s q → Bigon p p' → Square p' r s q
  S □∙₀⬭ B = □≡ B refl refl refl S

  -- e₄ ──q₁'──→ f₅
  -- ║           ║
  -- ║     ⬭     ║
  -- ║           ║
  -- b₁ ──q₁───→ c₂
  -- ↑           ↑
  -- p₀    □     r₂
  -- │           │
  -- a₀ ──s₃───→ d₃
  --
  _□∙₁⬭_ : {q' : b ≡ c} → Square p r s q → Bigon q q' → Square p r s q'
  S □∙₁⬭ B = □≡ refl B refl refl S

  -- b₁ ──q₁───→ c₂ ══════ f₅
  -- ↑           ↑         ↑
  -- p₀    □     r₂   ⬭    r₂'
  -- │           │         │
  -- a₀ ──s₃───→ d₃ ══════ e₄
  --
  _□∙₂⬭_ : {r' : d ≡ c} → Square p r s q → Bigon r r' → Square p r' s q
  S □∙₂⬭ B = □≡ refl refl B refl S

  -- b₁ ──q₁───→ c₂
  -- ↑           ↑
  -- p₀    □     r₂
  -- │           │
  -- a₀ ──s₃───→ d₃
  -- ║           ║
  -- ║     ⬭     ║
  -- ║           ║
  -- e₄ ──s₃'──→ f₅
  --
  _□∙₃⬭_ : {s' : a ≡ d} → Square p r s q → Bigon s s' → Square p r s' q
  S □∙₃⬭ B = □≡ refl refl refl B S

  -- e₄ ──q₁'──→ f₅
  -- ↑           ↑
  -- p₀'   □     r₂'
  -- │           │
  -- b₁ ──q₁───→ c₂
  -- ↑           ↑
  -- p₀    □     r₂
  -- │           │
  -- a₀ ──s₃───→ d₃
  --
  _□∙₁□_ : {b' c' : A} {p' : b ≡ b'} {r' : c ≡ c'} {q' : b' ≡ c'}
    → Square p r s q → Square p' r' q q' → Hexagon₀₂₃₅ p p' q' r' r s
  S □∙₁□ T = S ∙h T

  -- b₁ ──q₁───→ c₂ ──q₁'──→ f₅
  -- ↑           ↑           ↑
  -- p₀    □     r₂    □     r₂'
  -- │           │           │
  -- a₀ ──s₃───→ d₃ ──s₃'──→ e₄
  --
  _□∙₂□_ : {c' d' : A} {q' : c ≡ c'} {r' : d' ≡ c'} {s' : d ≡ d'}
    → Square p r s q → Square r r' s' q' → Hexagon₀₁₃₄ p q q' r' s' s
  S □∙₂□ T = S ∙v T

  -- b₁ ──q₁───→ c₂ ──q₁'──→ f₅ ──q₁''───→ h₇
  -- ↑           ↑           ↑             ↑
  -- p₀    □     r₂    □     r₂'     □     r₂''
  -- │           │           │             │
  -- a₀ ──s₃───→ d₃ ──s₃'──→ e₄ ──s₃''───→ g₆
  --
  _□∙∙₂□_∙∙₂□_ : {c' d' c'' d'' : A} {q' : c ≡ c'} {r' : d' ≡ c'} {s' : d ≡ d'}
      {q'' : c' ≡ c''} {r'' : d'' ≡ c''} {s'' : d' ≡ d''}
    → Square p r s q → Square r r' s' q' → Square r' r'' s'' q''
    → Square p r'' (s ∙∙ s' ∙∙ s'') (q ∙∙ q' ∙∙ q'')
  _□∙∙₂□_∙∙₂□_ {q' = q'} {s' = s'} {q'' = q''} {s'' = s''} S T U i j =
    hcomp (λ k →
            λ { (i = i0) → S (~ k) j
              ; (i = i1) → U k j
              ; (j = i0) → doubleCompPath-filler s s' s'' k i
              ; (j = i1) → doubleCompPath-filler q q' q'' k i })
            (T i j)
  -- _□∙₂□_ {q' = q'} {s' = s'} S T = □-slide (□worm (⬭refl₀₀₁₁ p) (∙-fill₀₀₂₁ q q') (flipSquare T) (∙-fill₀₀₂₁ s s')) S


module _ {a b c d e : A} {p : a ≡ b} {q : b ≡ c} {r : d ≡ c} {s : e ≡ d} {t : a ≡ e} where

  --       b₁ ──v──→ f₅
  --      ^  \       /
  --     /    q₁ □  w
  --    p₀     \   /
  --   /        v v
  -- a₀          c₂
  -- │     ⬠     ↑
  -- t₄          r₂
  -- ↓           │
  -- e₄ ──s₃───→ d₃
  --
  _⬠∙₁△₀₁₂₂_ : {f : A} {v : b ≡ f} {w : f ≡ c}
    → Pentagon∙ p q r s t → Triangle₀₁₂₂ v w q → Hexagon₀₂₃₅ p v w r s t
  _⬠∙₁△₀₁₂₂_ {v = v} {w = w} P T =
    let S : Hexagon₀₂₃₅ p v w refl r (t ∙ s)
        S = ⬠∙→⬠₀₁₂₃ P □∙₁□ T
        T : Square refl r (sym r) refl
        T j k = r (~ j ∨ k)
        R : Square r s (sym s) (sym r)
        R = sym-fill₀₁₀₂ r (sym s)
    in □-slide
         (□worm (λ j k → (p ∙ v) j) (λ i k → w i)
                (flipSquare (R □∙₁□ T)) (λ i k → ∙-fill₀₀₂₁ t s i (~ k)))
         S

private
  Square→doubleCompPath : {a b c d : A} {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {x : a ≡ d}
    → Square (sym p) r q x → p ∙∙ q ∙∙ r ≡ x
  Square→doubleCompPath {p = p} {q} {r} S i j =
    hcomp (λ k →
            λ { (j = i0) → p (~ k)
              ; (j = i1) → r k
              ; (i = i1) → S j k })
            (q j)

--       b₁
--      ^  \
--     /    q₁
--    p₀     \
--   /  ⬠₁    v
-- a₀ ──⬠₌───→ c₂
-- │           ↑
-- t₄   ⬠₂     r₂
-- ↓           │
-- e₄ ──s₃───→ d₃
-- (2,3) cell
--
record Pentagon {A : Type ℓ} {a b c d e : A}
    (p : a ≡ b) (q : b ≡ c) (r : d ≡ c) (s : e ≡ d) (t : a ≡ e)
    : Type ℓ where
  constructor pentagon
  field ⬠₌ : a ≡ c
  field ⬠₁ : Triangle₀₁₂₀ (sym p) ⬠₌ q
  field ⬠₂ : Square t (sym r) ⬠₌ s

open Pentagon

module _ {a b c d e : A} {p : a ≡ b} {q : b ≡ c} {r : d ≡ c} {s : e ≡ d} {t : a ≡ e} where
  opaque

    --       b₁
    --      ^  \
    --     /    q₁                b₁
    --    p₀     \               ^  \
    --   /  ⬠₁    v             /    q₁
    -- a₀ ──⬠₌───→ c₂   ↦      p₀  ∙  \
    -- │           ↑          /        v
    -- t₄   ⬠₂     r₂       a₀ ──⬠₌───→ c₂
    -- ↓           │
    -- e₄ ──s₃───→ d₃
    --
    ⬠₁∙ : (P : Pentagon p q r s t) → Triangle∙ p q (P .⬠₌)
    ⬠₁∙ P = ap (p ∙_) (sym (△₀₁₂₀→△∙ (P .⬠₁))) ∙ compPathl-cancel p (P .⬠₌)

    --       b₁                   b₁
    --      ^  \                 ^  \
    --     /    q₁              /    q₁
    --    p₀     \             p₀     \
    --   /  ⬠₁    v           /        v
    -- a₀ ──⬠₌───→ c₂   ↦   a₀          c₂
    -- │           ↑        │     ∙     ↑
    -- t₄   ⬠₂     r₂       t₄          r₂
    -- ↓           │        ↓           │
    -- e₄ ──s₃───→ d₃       e₄ ──s₃───→ d₃
    --
    ⬠→⬠∙ : Pentagon p q r s t → Pentagon∙ p q r s t
    ⬠→⬠∙ P = ⬠₁∙ P ∙ sym (□→□∙₀₃ (P .⬠₂))

    --       b₁
    --      ^  \
    --     /    q₁          b₁ ────q₁────→ c₂
    --    p₀     \          ↑              ↑
    --   /  ⬠₁    v         p₀    ₀₁₂₄     s₃ ∙ r₂
    -- a₀ ──⬠₌───→ c₂   ↦   │              │
    -- │           ↑        a₀ ────t₄────→ e₄
    -- t₄   ⬠₂     r₂
    -- ↓           │
    -- e₄ ──s₃───→ d₃
    --
    ⬠→⬠₀₁₂₄ : Pentagon p q r s t → ⬠₀₁₂₄ p q r s t
    ⬠→⬠₀₁₂₄ = ⬠∙→⬠₀₁₂₄ ∘ ⬠→⬠∙

--      b₁ ──q₁──→ c₂
--     ^             \
--    p₀     ⬡₁       r₂
--   /                 v
-- a₀ ───────⬡₌───────→ d₃
--   \                 ^
--    u₅     ⬡₂       s₃
--     v             /
--      f₅ ──t₄──→ e₄
-- (3,3) cell
--
record Hexagon {A : Type ℓ} {a b c d e f : A}
    (p : a ≡ b) (q : b ≡ c) (r : c ≡ d)
    (s : e ≡ d) (t : f ≡ e) (u : a ≡ f)
    : Type ℓ where
  constructor hexagon
  field ⬡₌ : a ≡ d
  field ⬡₁ : Square (sym p) r q ⬡₌
  field ⬡₂ : Square u (sym s) ⬡₌ t

open Hexagon

module _ {a b c d e f : A}
  {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : e ≡ d} {t : f ≡ e} {u : a ≡ f} where
  opaque

    ⬡→⬡∙∙ : Hexagon p q r s t u → Hexagon∙∙ p q r s t u
    ⬡→⬡∙∙ H =
      (p ∙∙ q ∙∙ r)
        ≡⟨ Square→doubleCompPath (H .⬡₁) ⟩
      H .⬡₌
        ≡⟨ sym (Square→doubleCompPath (λ i j → H .⬡₂ i (~ j))) ⟩
      (u ∙∙ t ∙∙ s)
        ∎

    ⬡∙∙→⬡ : Hexagon∙∙ p q r s t u → Hexagon p q r s t u
    ⬡∙∙→⬡ H .⬡₌ = p ∙∙ q ∙∙ r
    ⬡∙∙→⬡ H .⬡₁ = ∙∙-fill₅₀₃₄ p q (sym r)
    ⬡∙∙→⬡ H .⬡₂ = flipSquare (symP (doubleCompPath-filler u t s ▷ sym H))

    ⬡→⬡₁₅₄₂ : Hexagon p q r s t u → Hexagon₁₅₄₂ p q r s t u
    ⬡→⬡₁₅₄₂ H = H .⬡₁ ∙h H .⬡₂

    ⬡→⬡₁₂₄₅ : Hexagon p q r s t u → Hexagon₁₂₄₅ p q r s t u
    ⬡→⬡₁₂₄₅ H = flipSquare (⬡→⬡₁₅₄₂ H)

    ⬡→⬡∙ : Hexagon p q r s t u → Hexagon∙ p q r s t u
    ⬡→⬡∙ = ⬡∙∙→⬡∙ ∘ ⬡→⬡∙∙

    ⬡∙→⬡ : Hexagon∙ p q r s t u → Hexagon p q r s t u
    ⬡∙→⬡ = ⬡∙∙→⬡ ∘ ⬡∙→⬡∙∙

    --      b₁ ──q₁──→ c₂
    --     ^             \
    --    p₀     ⬡₁       r₂         d₃ ─────r₂⁻¹──────→ c₂
    --   /                 v         ↑                   ↑
    -- a₀ ───────⬡₌───────→ d₃   ↦   u₅ ∙ t₄ ∙ s₃  ₀₃₂₁  q₁
    --   \                 ^         │                   │
    --    u₅     ⬡₂       s₃         a₀ ──────p₀───────→ b₁
    --     v             /
    --      f₅ ──t₄──→ e₄
    --
    ⬡→⬡₀₃₂₁ : Hexagon p q r s t u → Hexagon₀₃₂₁ p q r s t u
    ⬡→⬡₀₃₂₁ = ⬡∙→⬡₀₃₂₁ ∘ ⬡→⬡∙

    --                                   b₁ ──q₁──→ c₂
    --                                  ^             \
    -- c₂ ────r₂────→ d₃               p₀     ⬡₁       r₂
    -- ↑              ↑               /                 v
    -- p₀ ∙ q₁  ₀₂₃₅  t₄ ∙ s₃   ↦   a₀ ───────⬡₌───────→ d₃
    -- │              │               \                 ^
    -- a₀ ────u₅────→ f₅               u₅     ⬡₂       s₃
    --                                  v             /
    --                                   f₅ ──t₄──→ e₄
    --
    ⬡₀₂₃₅→⬡ : Hexagon₀₂₃₅ p q r s t u → Hexagon p q r s t u
    ⬡₀₂₃₅→⬡ H .⬡₌ = p ∙∙ q ∙∙ r
    ⬡₀₂₃₅→⬡ H .⬡₁ = ∙∙-fill₅₀₃₄ p q (sym r)
    ⬡₀₂₃₅→⬡ H .⬡₂ =
      □-slide (□worm (⬭refl₀₀₁₁ u) (□-symⱼ (∙-fill₀₀₂₁ t s)) (□-refl r (sym s))
                     (□-symⱼ (∙∙-fill₀₀₂₃ p q (sym r))))
              (flipSquare H)

module _ {a b c d e f g h : A}
  {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : e ≡ d} {t : f ≡ e} {u : a ≡ f}
  {v : c ≡ g} {x : g ≡ h} {w : d ≡ h} where

  -- g₆ ────x─────→ h₇
  -- ↑              ↑
  -- v      □       w
  -- │              │
  -- c₂ ────r₂────→ d₃
  -- ↑              ↑
  -- p₀ ∙ q₁  ₀₂₃₅  t₄ ∙ s₃
  -- │              │
  -- a₀ ────u₅────→ f₅
  --
  _⬡₀₂₃₅∙₂□_ : Hexagon₀₂₃₅ p q r s t u → Square v w r x → Octagon∙₀₃₄₇ p q v x w s t u
  H ⬡₀₂₃₅∙₂□ S =
    □-slide (□worm (⬭→⬭₀₀₁₁ (assoc p q v)) (⬭refl₀₀₁₁ x)
                   (⬭→⬭₀₀₁₁ (assoc t s w)) (⬭refl₀₀₁₁ u))
            (H □∙₁□ S)

  --      b₁ ──q₁──→ c₂ ──v──→ g₆
  --     ^             \         \
  --    p₀              r₂  □     x
  --   /                 v         v
  -- a₀        ⬡          d₃ ──w──→ h₇
  --   \                 ^
  --    u₅              s₃
  --     v             /
  --      f₅ ──t₄──→ e₄
  --
  _⬡₂□_ : Hexagon p q r s t u → Square v w r x → Octagon∙₀₃₄₇ p q v x w s t u
  H ⬡₂□ S = ⬡∙→⬡₀₂₃₅ (⬡→⬡∙ H) ⬡₀₂₃₅∙₂□ S

module _ {a b c d e f : A}
  {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : e ≡ d} {t : f ≡ e} {u : a ≡ f} where

  ⬡-ap : ∀ {ℓ'} {B : Type ℓ'} (g : A → B) → Hexagon p q r s t u
    → Hexagon (ap g p) (ap g q) (ap g r) (ap g s) (ap g t) (ap g u)
  ⬡-ap g H .⬡₌ = ap g (H .⬡₌)
  ⬡-ap g H .⬡₁ = □-ap g (H .⬡₁)
  ⬡-ap g H .⬡₂ = □-ap g (H .⬡₂)

  opaque

    ⬡∙∙-ap : ∀ {ℓ'} {B : Type ℓ'} (g : A → B) → Hexagon∙∙ p q r s t u
      → Hexagon∙∙ (ap g p) (ap g q) (ap g r) (ap g s) (ap g t) (ap g u)
    ⬡∙∙-ap g H = sym (ap-∙∙ g p q r) ∙∙ ap (ap g) H ∙∙ ap-∙∙ g u t s
