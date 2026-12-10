module En.Prelude.Slide where

open import En.Prelude.Fillers public

private
  variable
    A : Type ℓ

--       .───  │       │  ┌────┐  ┌─────  ┌────┐        .───
--     .'      │       │  │    │  ├────   ├──┬─┘      .'
-- ───'        └─────  │  └────┘  └─────  │  └──  ───'
--

-- b₁' ─────────q'──────────→ c₂'
-- ↑  ^                      ^↑
-- │   \                    / │
-- │    e₁       □         /  │
-- │     \                e₂  │
-- │      \              /    │
-- │       \            /     │
-- │        b₁ ──q──→ c₂      │
-- │        ↑         ↑       │
-- p'  □    p         r   □   r'
-- │        │         │       │
-- │        a₀ ──s──→ d₃      │
-- │       /            \     │
-- │      /              \    │
-- │     /       □        e₃  │
-- │    e₀                 \  │
-- │   /                    \ │
-- │  v                      v│
-- a₀' ─────────s'──────────→ d₃'
--
record □Wormhole {ℓ} {A : Type ℓ} {a b c d a' b' c' d' : A}
    (p : a ≡ b) (q : b ≡ c) (r : d ≡ c) (s : a ≡ d)
    (p' : a' ≡ b') (q' : b' ≡ c') (r' : d' ≡ c') (s' : a' ≡ d') : Type ℓ where
  constructor □worm
  field
    {e₀} : a ≡ a'
    {e₁} : b ≡ b'
    {e₂} : c ≡ c'
    {e₃} : d ≡ d'
    S₀ : Square e₀ e₁ p p'
    S₁ : Square e₁ e₂ q q'
    S₂ : Square e₃ e₂ r r'
    S₃ : Square e₀ e₃ s s'


module _ {a b c a' b' c' a'' b'' c'' : A}
  {p : a ≡ b} {q : b ≡ c} {p' : a' ≡ b'} {q' : b' ≡ c'} {p'' : a'' ≡ b''} {q'' : b'' ≡ c''}
  {e₀ : a ≡ a'} {e₁ : b ≡ b'} {e₂ : c ≡ c'} {f₀ : a' ≡ a''} {f₁ : b' ≡ b''} {f₂ : c' ≡ c''} where

  opaque

    ∙v-∙h : (S₀ : Square p p' e₀ e₁) (S₁ : Square q q' e₁ e₂) (T₀ : Square p' p'' f₀ f₁) (T₁ : Square q' q'' f₁ f₂)
      → (S₀ ∙v T₀) ∙h (S₁ ∙v T₁) ≡ (S₀ ∙h S₁) ∙v (T₀ ∙h T₁)
    ∙v-∙h S₀ S₁ T₀ T₁ = sorry -- TODO: interchange of ∙v and ∙h (∙v-∙h)


module _ {a b c d e f g h : A}
  {p : a ≡ b} {q : b ≡ c} {r : d ≡ c} {s : a ≡ d} {w : c ≡ f} {x : e ≡ f} {v : d ≡ e}
  {w' : f ≡ h} {x' : g ≡ h} {v' : e ≡ g} where

  -- b₁ ──q₁──→ c₂ ──w──→ f₅ ──w'──→ h₇
  -- ↑          ↑         ↑          ↑
  -- p₀   □     r₂   □    x    □     x'
  -- │          │         │          │
  -- a₀ ──s₃──→ d₃ ──v──→ e₄ ──v'──→ g₆
  --
  _∙∙v_∙∙v_ : Square p r s q → Square r x v w → Square x x' v' w'
    → Square p x' (s ∙∙ v ∙∙ v') (q ∙∙ w ∙∙ w')
  (S ∙∙v T ∙∙v U) i j = ((λ i → S i j) ∙∙ (λ i → T i j) ∙∙ (λ i → U i j)) i


module _ where

  private
    variable
      a b c d : A
      a' b' c' d' : A
      a'' b'' c'' d'' : A
      p : a ≡ b
      q : b ≡ c
      r : d ≡ c
      s : a ≡ d
      p' : a' ≡ b'
      q' : b' ≡ c'
      r' : d' ≡ c'
      s' : a' ≡ d'
      p'' : a'' ≡ b''
      q'' : b'' ≡ c''
      r'' : d'' ≡ c''
      s'' : a'' ≡ d''

  open □Wormhole

  □worm-refl : (p : a ≡ b) (q : b ≡ c) (r : d ≡ c) (s : a ≡ d) → □Wormhole p q r s p q r s
  □worm-refl {a = a} p q r s .e₀ _ = a
  □worm-refl {b = b} p q r s .e₁ _ = b
  □worm-refl {c = c} p q r s .e₂ _ = c
  □worm-refl {d = d} p q r s .e₃ _ = d
  □worm-refl p q r s .S₀ = ⬭refl₀₀₁₁ p
  □worm-refl p q r s .S₁ = ⬭refl₀₀₁₁ q
  □worm-refl p q r s .S₂ = ⬭refl₀₀₁₁ r
  □worm-refl p q r s .S₃ = ⬭refl₀₀₁₁ s

  □worm-sym : □Wormhole p q r s p' q' r' s' → □Wormhole p' q' r' s' p q r s
  □worm-sym W .e₀ = sym (W .e₀)
  □worm-sym W .e₁ = sym (W .e₁)
  □worm-sym W .e₂ = sym (W .e₂)
  □worm-sym W .e₃ = sym (W .e₃)
  □worm-sym W .S₀ i j = W .S₀ i (~ j)
  □worm-sym W .S₁ i j = W .S₁ i (~ j)
  □worm-sym W .S₂ i j = W .S₂ i (~ j)
  □worm-sym W .S₃ i j = W .S₃ i (~ j)

  □worm-∙ : □Wormhole p q r s p' q' r' s' → □Wormhole p' q' r' s' p'' q'' r'' s''
    → □Wormhole p q r s p'' q'' r'' s''
  □worm-∙ W W' .e₀ = W .e₀ ∙ W' .e₀
  □worm-∙ W W' .e₁ = W .e₁ ∙ W' .e₁
  □worm-∙ W W' .e₂ = W .e₂ ∙ W' .e₂
  □worm-∙ W W' .e₃ = W .e₃ ∙ W' .e₃
  □worm-∙ W W' .S₀ = W .S₀ ∙h W' .S₀
  □worm-∙ W W' .S₁ = W .S₁ ∙h W' .S₁
  □worm-∙ W W' .S₂ = W .S₂ ∙h W' .S₂
  □worm-∙ W W' .S₃ = W .S₃ ∙h W' .S₃

  □-slide-faces : {A : Type ℓ} {a b c d a' b' c' d' : A} {p : a ≡ b} {q : b ≡ c} {r : d ≡ c} {s : a ≡ d}
    {p' : a' ≡ b'} {q' : b' ≡ c'} {r' : d' ≡ c'} {s' : a' ≡ d'}
    → □Wormhole p q r s p' q' r' s' → (i j k : I) → Partial (i ∨ ~ i ∨ j ∨ ~ j) A
  □-slide-faces W i j k (i = i0) = W .S₀ j k
  □-slide-faces W i j k (i = i1) = W .S₂ j k
  □-slide-faces W i j k (j = i0) = W .S₃ i k
  □-slide-faces W i j k (j = i1) = W .S₁ i k

  -- b₁' ─────────q'──────────→ c₂'
  -- ↑  ^                      ^↑
  -- │   \                    / │
  -- │    e₁       □         /  │
  -- │     \                e₂  │
  -- │      \              /    │
  -- │       \            /     │
  -- │        b₁ ──q──→ c₂      │
  -- │        ↑         ↑       │
  -- p'  □    p    □    r   □   r'
  -- │        │         │       │
  -- │        a₀ ──s──→ d₃      │
  -- │       /            \     │
  -- │      /              \    │
  -- │     /       □        e₃  │
  -- │    e₀                 \  │
  -- │   /                    \ │
  -- │  v                      v│
  -- a₀' ─────────s'──────────→ d₃'
  --
  □-slide : □Wormhole p q r s p' q' r' s' → Square p r s q → Square p' r' s' q'
  □-slide W S i j = hcomp (□-slide-faces W i j) (S i j)

  opaque

    □-slide-fill : (W : □Wormhole p q r s p' q' r' s') (S : Square p r s q)
      → PathP (λ i → Square (W .S₃ i) (W .S₁ i) (S i) (□-slide W S i)) (W .S₀) (W .S₂)
    □-slide-fill W S i j k = hfill (□-slide-faces W i j) (inS (S i j)) k

    □-slide-uniq : (W : □Wormhole p q r s p' q' r' s') {S : Square p r s q} {S' : Square p' r' s' q'}
      → PathP (λ i → Square (W .S₃ i) (W .S₁ i) (S i) (S' i)) (W .S₀) (W .S₂)
      → □-slide W S ≡ S'
    □-slide-uniq W C = sorry -- TODO: uniqueness of the slide lid (□-slide-uniq)

    □-slide-refl : (S : Square p r s q) → □-slide (□worm-refl p q r s) S ≡ S
    □-slide-refl S = □-slide-uniq (□worm-refl _ _ _ _) (λ i j _ → S i j)

    □-slide-sym : (W : □Wormhole p q r s p' q' r' s') (S : Square p r s q)
      → □-slide (□worm-sym W) (□-slide W S) ≡ S
    □-slide-sym W S = sorry -- TODO: slide back along the reversed wormhole (□-slide-sym)

    □-slide≃ : □Wormhole p q r s p' q' r' s' → Square p r s q ≃ Square p' r' s' q'
    □-slide≃ W = isoEquiv (□-slide W) (□-slide (□worm-sym W)) (□-slide-sym (□worm-sym W) , □-slide-sym W)

    □-slide-∙ : (W : □Wormhole p q r s p' q' r' s') (W' : □Wormhole p' q' r' s' p'' q'' r'' s'')
      (S : Square p r s q)
      → □-slide (□worm-∙ W W') S ≡ □-slide W' (□-slide W S)
    □-slide-∙ W W' S = sorry -- TODO: slide along stacked side squares (□-slide-∙)


--     ─────────────p'──────────────→
--                     □
--                  ──p──→
-- a₀' ──e₀⁻¹──→ a₀        b₁ ──e₁──→ b₁'
--                  ──q──→
--                     □
--     ─────────────q'──────────────→
--
record ⬭Wormhole {ℓ} {A : Type ℓ} {a b a' b' : A} (p q : a ≡ b) (p' q' : a' ≡ b') : Type ℓ where
  constructor ⬭worm
  field
    {e₀} : a ≡ a'
    {e₁} : b ≡ b'
    S₀ : Square e₀ e₁ p p'
    S₁ : Square e₀ e₁ q q'

module _ where

  private
    variable
      a b : A
      a' b' : A
      a'' b'' : A
      p q : a ≡ b
      p' q' : a' ≡ b'
      p'' q'' : a'' ≡ b''

  open □Wormhole
  open ⬭Wormhole

  ⬭worm-refl : (p q : a ≡ b) → ⬭Wormhole p q p q
  ⬭worm-refl {a = a} p q .e₀ _ = a
  ⬭worm-refl {b = b} p q .e₁ _ = b
  ⬭worm-refl p q .S₀ = ⬭refl₀₀₁₁ p
  ⬭worm-refl p q .S₁ = ⬭refl₀₀₁₁ q

  ⬭worm-sym : ⬭Wormhole p q p' q' → ⬭Wormhole p' q' p q
  ⬭worm-sym W .e₀ = sym (W .e₀)
  ⬭worm-sym W .e₁ = sym (W .e₁)
  ⬭worm-sym W .S₀ i j = W .S₀ i (~ j)
  ⬭worm-sym W .S₁ i j = W .S₁ i (~ j)

  ⬭worm-∙ : ⬭Wormhole p q p' q' → ⬭Wormhole p' q' p'' q'' → ⬭Wormhole p q p'' q''
  ⬭worm-∙ W W' .e₀ = W .e₀ ∙ W' .e₀
  ⬭worm-∙ W W' .e₁ = W .e₁ ∙ W' .e₁
  ⬭worm-∙ W W' .S₀ = W .S₀ ∙h W' .S₀
  ⬭worm-∙ W W' .S₁ = W .S₁ ∙h W' .S₁

  ⬭₀₁₁₀worm : ⬭Wormhole p q p' q' → □Wormhole p refl q refl p' refl q' refl
  ⬭₀₁₁₀worm W .e₀ = W .e₀
  ⬭₀₁₁₀worm W .e₁ = W .e₁
  ⬭₀₁₁₀worm W .e₂ = W .e₁
  ⬭₀₁₁₀worm W .e₃ = W .e₀
  ⬭₀₁₁₀worm W .S₀ = W .S₀
  ⬭₀₁₁₀worm W .S₁ = ⬭refl₀₁₁₀ (W .e₁)
  ⬭₀₁₁₀worm W .S₂ = W .S₁
  ⬭₀₁₁₀worm W .S₃ = ⬭refl₀₁₁₀ (W .e₀)

  --     ──────────────p'──────────────→
  --                     □
  --                  ──p───→
  -- a₀' ──e₀⁻¹──→ a₀    ⬭    b₁ ──e₁──→ b₁'
  --                  ──q───→
  --                     □
  --     ──────────────q'──────────────→
  --
  ⬭-slide : ⬭Wormhole p q p' q' → Bigon p q → Bigon p' q'
  ⬭-slide W = □-slide (⬭₀₁₁₀worm W)

  opaque

    ⬭-slide-fill : (W : ⬭Wormhole p q p' q') (B : Bigon p q)
      → PathP (λ i → Square (W .e₀) (W .e₁) (B i) (⬭-slide W B i)) (W .S₀) (W .S₁)
    ⬭-slide-fill W = □-slide-fill (⬭₀₁₁₀worm W)

    ⬭-slide-uniq : (W : ⬭Wormhole p q p' q') {B : Bigon p q} {B' : Bigon p' q'}
      → PathP (λ i → Square (W .e₀) (W .e₁) (B i) (B' i)) (W .S₀) (W .S₁)
      → ⬭-slide W B ≡ B'
    ⬭-slide-uniq W = □-slide-uniq (⬭₀₁₁₀worm W)

    ⬭-slide-refl : (B : Bigon p q) → ⬭-slide (⬭worm-refl p q) B ≡ B
    ⬭-slide-refl = □-slide-refl

    ⬭-slide-sym : (W : ⬭Wormhole p q p' q') (B : Bigon p q) → ⬭-slide (⬭worm-sym W) (⬭-slide W B) ≡ B
    ⬭-slide-sym W = □-slide-sym (⬭₀₁₁₀worm W)

    ⬭-slide≃ : ⬭Wormhole p q p' q' → Bigon p q ≃ Bigon p' q'
    ⬭-slide≃ W = □-slide≃ (⬭₀₁₁₀worm W)

    ⬭-slide-∙ : (W : ⬭Wormhole p q p' q') (W' : ⬭Wormhole p' q' p'' q'') (B : Bigon p q)
      → ⬭-slide (⬭worm-∙ W W') B ≡ ⬭-slide W' (⬭-slide W B)
    ⬭-slide-∙ W W' = □-slide-∙ (⬭₀₁₁₀worm W) (⬭₀₁₁₀worm W')


module _ where

  private
    variable
      a b c d : A
      a' b' c' d' : A
      a'' b'' c'' d'' : A
      p : a ≡ b
      q : b ≡ c
      r : d ≡ c
      s : a ≡ d
      p' : a' ≡ b'
      q' : b' ≡ c'
      r' : d' ≡ c'
      s' : a' ≡ d'
      p'' : a'' ≡ b''
      q'' : b'' ≡ c''
      r'' : d'' ≡ c''
      s'' : a'' ≡ d''

  open □Wormhole
  open ⬭Wormhole

  □∙worm : □Wormhole p q r s p' q' r' s' → ⬭Wormhole (p ∙ q) (s ∙ r) (p' ∙ q') (s' ∙ r')
  □∙worm W .e₀ = W .e₀
  □∙worm W .e₁ = W .e₂
  □∙worm W .S₀ = W .S₀ ∙v W .S₁
  □∙worm W .S₁ = W .S₃ ∙v W .S₂

  opaque

    □∙worm-∙ : (W : □Wormhole p q r s p' q' r' s') (W' : □Wormhole p' q' r' s' p'' q'' r'' s'')
      → □∙worm (□worm-∙ W W') ≡ ⬭worm-∙ (□∙worm W) (□∙worm W')
    □∙worm-∙ W W' i .e₀ = W .e₀ ∙ W' .e₀
    □∙worm-∙ W W' i .e₁ = W .e₂ ∙ W' .e₂
    □∙worm-∙ W W' i .S₀ = ∙v-∙h (W .S₀) (W' .S₀) (W .S₁) (W' .S₁) (~ i)
    □∙worm-∙ W W' i .S₁ = ∙v-∙h (W .S₃) (W' .S₃) (W .S₂) (W' .S₂) (~ i)

  □∙-slide : □Wormhole p q r s p' q' r' s' → Square∙ p q r s → Square∙ p' q' r' s'
  □∙-slide W = ⬭-slide (□∙worm W)

  opaque

    □∙-slide-fill : (W : □Wormhole p q r s p' q' r' s') (S : Square∙ p q r s)
      → PathP (λ i → Square (W .e₀) (W .e₂) (S i) (□∙-slide W S i)) (□∙worm W .S₀) (□∙worm W .S₁)
    □∙-slide-fill W = ⬭-slide-fill (□∙worm W)

    □∙-slide-uniq : (W : □Wormhole p q r s p' q' r' s') {S : Square∙ p q r s} {S' : Square∙ p' q' r' s'}
      → PathP (λ i → Square (W .e₀) (W .e₂) (S i) (S' i)) (□∙worm W .S₀) (□∙worm W .S₁)
      → □∙-slide W S ≡ S'
    □∙-slide-uniq W = ⬭-slide-uniq (□∙worm W)

    □∙-slide-refl : (S : Square∙ p q r s) → □∙-slide (□worm-refl p q r s) S ≡ S
    □∙-slide-refl = ⬭-slide-refl

    □∙-slide-sym : (W : □Wormhole p q r s p' q' r' s') (S : Square∙ p q r s)
      → □∙-slide (□worm-sym W) (□∙-slide W S) ≡ S
    □∙-slide-sym W = ⬭-slide-sym (□∙worm W)

    □∙-slide≃ : □Wormhole p q r s p' q' r' s' → Square∙ p q r s ≃ Square∙ p' q' r' s'
    □∙-slide≃ W = ⬭-slide≃ (□∙worm W)

    □∙-slide-∙ : (W : □Wormhole p q r s p' q' r' s') (W' : □Wormhole p' q' r' s' p'' q'' r'' s'')
      (S : Square∙ p q r s)
      → □∙-slide (□worm-∙ W W') S ≡ □∙-slide W' (□∙-slide W S)
    □∙-slide-∙ W W' S = ap (flip ⬭-slide S) (□∙worm-∙ W W') ∙ ⬭-slide-∙ (□∙worm W) (□∙worm W') S


-- b₁' ────────────q'─────────────→ c₂'
-- ↑  ^                            ^│
-- │   \                          / │
-- │    \                        /  │
-- │     \                      /   │
-- │      e₁        □          e₂   │
-- │       \                  /     │
-- p'       \                /      r'
-- │         \              /       │
-- │     □    \            /  □     │
-- │           b₁ ──q──→ c₂         │
-- │           ↑         │          │
-- │           p         r          │
-- │           │         ↓          ↓
-- a₀' ─e₀⁻¹─→ a₀        d₃ ──e₃──→ d₃'
-- │           │         ↑          ↑
-- │           u         s          │
-- │           ↓         │          │
-- │     □     f₅ ──t──→ e₄   □     │
-- │          /            \        │
-- │         /              \       │
-- u'       /                \      s'
-- │       /                  \     │
-- │      e₅        □          e₄   │
-- │     /                      \   │
-- │    /                        \  │
-- │   /                          \ │
-- ↓  v                            v│
-- f₅' ────────────t'─────────────→ e₄'
--
record ⬡Wormhole {ℓ} {A : Type ℓ} {a b c d e f a' b' c' d' e' f' : A}
    (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (s : e ≡ d) (t : f ≡ e) (u : a ≡ f)
    (p' : a' ≡ b') (q' : b' ≡ c') (r' : c' ≡ d') (s' : e' ≡ d') (t' : f' ≡ e') (u' : a' ≡ f') : Type ℓ where
  constructor ⬡worm
  field
    {e₀} : a ≡ a'
    {e₁} : b ≡ b'
    {e₂} : c ≡ c'
    {e₃} : d ≡ d'
    {e₄} : e ≡ e'
    {e₅} : f ≡ f'
    S₀ : Square e₀ e₁ p p'
    S₁ : Square e₁ e₂ q q'
    S₂ : Square e₂ e₃ r r'
    S₃ : Square e₄ e₃ s s'
    S₄ : Square e₅ e₄ t t'
    S₅ : Square e₀ e₅ u u'

module _ where

  private
    variable
      a b c d e f : A
      a' b' c' d' e' f' : A
      a'' b'' c'' d'' e'' f'' : A
      p : a ≡ b
      q : b ≡ c
      r : c ≡ d
      s : e ≡ d
      t : f ≡ e
      u : a ≡ f
      p' : a' ≡ b'
      q' : b' ≡ c'
      r' : c' ≡ d'
      s' : e' ≡ d'
      t' : f' ≡ e'
      u' : a' ≡ f'
      p'' : a'' ≡ b''
      q'' : b'' ≡ c''
      r'' : c'' ≡ d''
      s'' : e'' ≡ d''
      t'' : f'' ≡ e''
      u'' : a'' ≡ f''

  open □Wormhole
  open ⬭Wormhole
  open ⬡Wormhole

  ⬡worm-refl : (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (s : e ≡ d) (t : f ≡ e) (u : a ≡ f)
    → ⬡Wormhole p q r s t u p q r s t u
  ⬡worm-refl {a = a} p q r s t u .e₀ _ = a
  ⬡worm-refl {b = b} p q r s t u .e₁ _ = b
  ⬡worm-refl {c = c} p q r s t u .e₂ _ = c
  ⬡worm-refl {d = d} p q r s t u .e₃ _ = d
  ⬡worm-refl {e = e} p q r s t u .e₄ _ = e
  ⬡worm-refl {f = f} p q r s t u .e₅ _ = f
  ⬡worm-refl p q r s t u .S₀ = ⬭refl₀₀₁₁ p
  ⬡worm-refl p q r s t u .S₁ = ⬭refl₀₀₁₁ q
  ⬡worm-refl p q r s t u .S₂ = ⬭refl₀₀₁₁ r
  ⬡worm-refl p q r s t u .S₃ = ⬭refl₀₀₁₁ s
  ⬡worm-refl p q r s t u .S₄ = ⬭refl₀₀₁₁ t
  ⬡worm-refl p q r s t u .S₅ = ⬭refl₀₀₁₁ u

  ⬡worm-sym : ⬡Wormhole p q r s t u p' q' r' s' t' u' → ⬡Wormhole p' q' r' s' t' u' p q r s t u
  ⬡worm-sym W .e₀ = sym (W .e₀)
  ⬡worm-sym W .e₁ = sym (W .e₁)
  ⬡worm-sym W .e₂ = sym (W .e₂)
  ⬡worm-sym W .e₃ = sym (W .e₃)
  ⬡worm-sym W .e₄ = sym (W .e₄)
  ⬡worm-sym W .e₅ = sym (W .e₅)
  ⬡worm-sym W .S₀ i j = W .S₀ i (~ j)
  ⬡worm-sym W .S₁ i j = W .S₁ i (~ j)
  ⬡worm-sym W .S₂ i j = W .S₂ i (~ j)
  ⬡worm-sym W .S₃ i j = W .S₃ i (~ j)
  ⬡worm-sym W .S₄ i j = W .S₄ i (~ j)
  ⬡worm-sym W .S₅ i j = W .S₅ i (~ j)

  ⬡worm-∙ : ⬡Wormhole p q r s t u p' q' r' s' t' u' → ⬡Wormhole p' q' r' s' t' u' p'' q'' r'' s'' t'' u''
    → ⬡Wormhole p q r s t u p'' q'' r'' s'' t'' u''
  ⬡worm-∙ W W' .e₀ = W .e₀ ∙ W' .e₀
  ⬡worm-∙ W W' .e₁ = W .e₁ ∙ W' .e₁
  ⬡worm-∙ W W' .e₂ = W .e₂ ∙ W' .e₂
  ⬡worm-∙ W W' .e₃ = W .e₃ ∙ W' .e₃
  ⬡worm-∙ W W' .e₄ = W .e₄ ∙ W' .e₄
  ⬡worm-∙ W W' .e₅ = W .e₅ ∙ W' .e₅
  ⬡worm-∙ W W' .S₀ = W .S₀ ∙h W' .S₀
  ⬡worm-∙ W W' .S₁ = W .S₁ ∙h W' .S₁
  ⬡worm-∙ W W' .S₂ = W .S₂ ∙h W' .S₂
  ⬡worm-∙ W W' .S₃ = W .S₃ ∙h W' .S₃
  ⬡worm-∙ W W' .S₄ = W .S₄ ∙h W' .S₄
  ⬡worm-∙ W W' .S₅ = W .S₅ ∙h W' .S₅

  ⬡∙worm : ⬡Wormhole p q r s t u p' q' r' s' t' u'
    → ⬭Wormhole (p ∙ q ∙ r) (u ∙ t ∙ s) (p' ∙ q' ∙ r') (u' ∙ t' ∙ s')
  ⬡∙worm W .e₀ = W .e₀
  ⬡∙worm W .e₁ = W .e₃
  ⬡∙worm W .S₀ = W .S₀ ∙v (W .S₁ ∙v W .S₂)
  ⬡∙worm W .S₁ = W .S₅ ∙v (W .S₄ ∙v W .S₃)

  opaque

    ⬡∙worm-∙ : (W : ⬡Wormhole p q r s t u p' q' r' s' t' u')
      (W' : ⬡Wormhole p' q' r' s' t' u' p'' q'' r'' s'' t'' u'')
      → ⬡∙worm (⬡worm-∙ W W') ≡ ⬭worm-∙ (⬡∙worm W) (⬡∙worm W')
    ⬡∙worm-∙ W W' i .e₀ = W .e₀ ∙ W' .e₀
    ⬡∙worm-∙ W W' i .e₁ = W .e₃ ∙ W' .e₃
    ⬡∙worm-∙ W W' i .S₀ =
      ( ap ((W .S₀ ∙h W' .S₀) ∙v_) (sym (∙v-∙h (W .S₁) (W' .S₁) (W .S₂) (W' .S₂)))
      ∙ sym (∙v-∙h (W .S₀) (W' .S₀) (W .S₁ ∙v W .S₂) (W' .S₁ ∙v W' .S₂)) ) i
    ⬡∙worm-∙ W W' i .S₁ =
      ( ap ((W .S₅ ∙h W' .S₅) ∙v_) (sym (∙v-∙h (W .S₄) (W' .S₄) (W .S₃) (W' .S₃)))
      ∙ sym (∙v-∙h (W .S₅) (W' .S₅) (W .S₄ ∙v W .S₃) (W' .S₄ ∙v W' .S₃)) ) i

  ⬡₀₁₃₄worm : ⬡Wormhole p q r s t u p' q' r' s' t' u'
    → □Wormhole p (q ∙ r) s (u ∙ t) p' (q' ∙ r') s' (u' ∙ t')
  ⬡₀₁₃₄worm W .e₀ = W .e₀
  ⬡₀₁₃₄worm W .e₁ = W .e₁
  ⬡₀₁₃₄worm W .e₂ = W .e₃
  ⬡₀₁₃₄worm W .e₃ = W .e₄
  ⬡₀₁₃₄worm W .S₀ = W .S₀
  ⬡₀₁₃₄worm W .S₁ = W .S₁ ∙v W .S₂
  ⬡₀₁₃₄worm W .S₂ = W .S₃
  ⬡₀₁₃₄worm W .S₃ = W .S₅ ∙v W .S₄

  -- b₁' ────────────q'─────────────→ c₂'
  -- ↑  ^                            ^│
  -- │   \                          / │
  -- │    \                        /  │
  -- │     \                      /   │
  -- │      e₁        □          e₂   │
  -- │       \                  /     │
  -- p'       \                /      r'
  -- │         \              /       │
  -- │     □    \            /  □     │
  -- │           b₁ ──q──→ c₂         │
  -- │           ↑         │          │
  -- │           p         r          │
  -- │           │         ↓          ↓
  -- a₀' ─e₀⁻¹─→ a₀   ⬡    d₃ ──e₃──→ d₃'
  -- │           │         ↑          ↑
  -- │           u         s          │
  -- │           ↓         │          │
  -- │     □     f₅ ──t──→ e₄   □     │
  -- │          /            \        │
  -- │         /              \       │
  -- u'       /                \      s'
  -- │       /                  \     │
  -- │      e₅        □          e₄   │
  -- │     /                      \   │
  -- │    /                        \  │
  -- │   /                          \ │
  -- ↓  v                            v│
  -- f₅' ────────────t'─────────────→ e₄'
  --
  ⬡∙-slide : ⬡Wormhole p q r s t u p' q' r' s' t' u' → Hexagon∙ p q r s t u → Hexagon∙ p' q' r' s' t' u'
  ⬡∙-slide W = ⬭-slide (⬡∙worm W)

  opaque

    ⬡∙-slide-fill : (W : ⬡Wormhole p q r s t u p' q' r' s' t' u') (H : Hexagon∙ p q r s t u)
      → PathP (λ i → Square (W .e₀) (W .e₃) (H i) (⬡∙-slide W H i))
          (⬡∙worm W .S₀) (⬡∙worm W .S₁)
    ⬡∙-slide-fill W = ⬭-slide-fill (⬡∙worm W)

    ⬡∙-slide-uniq : (W : ⬡Wormhole p q r s t u p' q' r' s' t' u')
      {H : Hexagon∙ p q r s t u} {H' : Hexagon∙ p' q' r' s' t' u'}
      → PathP (λ i → Square (W .e₀) (W .e₃) (H i) (H' i))
          (⬡∙worm W .S₀) (⬡∙worm W .S₁)
      → ⬡∙-slide W H ≡ H'
    ⬡∙-slide-uniq W = ⬭-slide-uniq (⬡∙worm W)

    ⬡∙-slide-refl : (H : Hexagon∙ p q r s t u) → ⬡∙-slide (⬡worm-refl p q r s t u) H ≡ H
    ⬡∙-slide-refl = ⬭-slide-refl

    ⬡∙-slide-sym : (W : ⬡Wormhole p q r s t u p' q' r' s' t' u') (H : Hexagon∙ p q r s t u)
      → ⬡∙-slide (⬡worm-sym W) (⬡∙-slide W H) ≡ H
    ⬡∙-slide-sym W = ⬭-slide-sym (⬡∙worm W)

    ⬡∙-slide≃ : ⬡Wormhole p q r s t u p' q' r' s' t' u' → Hexagon∙ p q r s t u ≃ Hexagon∙ p' q' r' s' t' u'
    ⬡∙-slide≃ W = ⬭-slide≃ (⬡∙worm W)

    ⬡∙-slide-∙ : (W : ⬡Wormhole p q r s t u p' q' r' s' t' u')
      (W' : ⬡Wormhole p' q' r' s' t' u' p'' q'' r'' s'' t'' u'') (H : Hexagon∙ p q r s t u)
      → ⬡∙-slide (⬡worm-∙ W W') H ≡ ⬡∙-slide W' (⬡∙-slide W H)
    ⬡∙-slide-∙ W W' H = ap (flip ⬭-slide H) (⬡∙worm-∙ W W') ∙ ⬭-slide-∙ (⬡∙worm W) (⬡∙worm W') H

  ⬡∙∙worm : ⬡Wormhole p q r s t u p' q' r' s' t' u'
    → ⬭Wormhole (p ∙∙ q ∙∙ r) (u ∙∙ t ∙∙ s) (p' ∙∙ q' ∙∙ r') (u' ∙∙ t' ∙∙ s')
  ⬡∙∙worm W .e₀ = W .e₀
  ⬡∙∙worm W .e₁ = W .e₃
  ⬡∙∙worm W .S₀ = W .S₀ ∙∙v W .S₁ ∙∙v W .S₂
  ⬡∙∙worm W .S₁ = W .S₅ ∙∙v W .S₄ ∙∙v W .S₃

  -- b₁' ────────────q₁'─────────────→ c₂'
  -- ↑  ^                             ^│
  -- │   e₁                         e₂ │
  -- │    \                         /  │
  -- │     \                       /   │
  -- │      \         □           /    │
  -- │       \                   /     │
  -- p₀'      \                 /      r₂'
  -- │         \               /       │
  -- │     □    \             /  □     │
  -- │           b₁ ──q₁──→ c₂         │
  -- │           ↑          │          │
  -- │           p₀         r₂         │
  -- │           │          ↓          ↓
  -- a₀' ─e₀⁻¹─→ a₀   ⬡     d₃ ──e₃──→ d₃'
  -- │           │          ↑          ↑
  -- │           u₅         s₃         │
  -- │           ↓          │          │
  -- │     □     f₅ ──t₄──→ e₄   □     │
  -- │          /             \        │
  -- │         /               \       │
  -- u₅'      /                 \      s₃'
  -- │       /                   \     │
  -- │      /         □           \    │
  -- │     /                       \   │
  -- │    /                         \  │
  -- │   e₅                         e₄ │
  -- ↓  v                             v│
  -- f₅' ────────────t₄'─────────────→ e₄'
  --
  ⬡∙∙-slide : ⬡Wormhole p q r s t u p' q' r' s' t' u' → Hexagon∙∙ p q r s t u → Hexagon∙∙ p' q' r' s' t' u'
  ⬡∙∙-slide W = ⬭-slide (⬡∙∙worm W)

  opaque

    ⬡∙∙-slide-fill : (W : ⬡Wormhole p q r s t u p' q' r' s' t' u') (H : Hexagon∙∙ p q r s t u)
      → PathP (λ i → Square (W .e₀) (W .e₃) (H i) (⬡∙∙-slide W H i))
          (⬡∙∙worm W .S₀) (⬡∙∙worm W .S₁)
    ⬡∙∙-slide-fill W = ⬭-slide-fill (⬡∙∙worm W)

    ⬡∙∙-slide-uniq : (W : ⬡Wormhole p q r s t u p' q' r' s' t' u')
      {H : Hexagon∙∙ p q r s t u} {H' : Hexagon∙∙ p' q' r' s' t' u'}
      → PathP (λ i → Square (W .e₀) (W .e₃) (H i) (H' i))
          (⬡∙∙worm W .S₀) (⬡∙∙worm W .S₁)
      → ⬡∙∙-slide W H ≡ H'
    ⬡∙∙-slide-uniq W = ⬭-slide-uniq (⬡∙∙worm W)

    ⬡∙∙-slide-refl : (H : Hexagon∙∙ p q r s t u) → ⬡∙∙-slide (⬡worm-refl p q r s t u) H ≡ H
    ⬡∙∙-slide-refl = ⬭-slide-refl

    ⬡∙∙-slide-sym : (W : ⬡Wormhole p q r s t u p' q' r' s' t' u') (H : Hexagon∙∙ p q r s t u)
      → ⬡∙∙-slide (⬡worm-sym W) (⬡∙∙-slide W H) ≡ H
    ⬡∙∙-slide-sym W = ⬭-slide-sym (⬡∙∙worm W)

    ⬡∙∙-slide≃ : ⬡Wormhole p q r s t u p' q' r' s' t' u' → Hexagon∙∙ p q r s t u ≃ Hexagon∙∙ p' q' r' s' t' u'
    ⬡∙∙-slide≃ W = ⬭-slide≃ (⬡∙∙worm W)
