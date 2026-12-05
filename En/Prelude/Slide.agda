module En.Prelude.Slide where

open import En.Prelude.Fillers public

private
  variable
    A : Type ℓ

--       .───  │       │  ┌────┐  ┌─────  ┌────┐        .───
--     .'      │       │  │    │  ├────   ├──┬─┘      .'
-- ───'        └─────  │  └────┘  └─────  │  └──  ───'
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
    S₀ : Square p p' e₀ e₁
    S₁ : Square q q' e₁ e₂
    S₂ : Square r r' e₃ e₂
    S₃ : Square s s' e₀ e₃


module _ {a b c a' b' c' a'' b'' c'' : A}
  {p : a ≡ b} {q : b ≡ c} {p' : a' ≡ b'} {q' : b' ≡ c'} {p'' : a'' ≡ b''} {q'' : b'' ≡ c''}
  {e₀ : a ≡ a'} {e₁ : b ≡ b'} {e₂ : c ≡ c'} {f₀ : a' ≡ a''} {f₁ : b' ≡ b''} {f₂ : c' ≡ c''} where

  opaque

    ∙v-∙h : (S₀ : Square p p' e₀ e₁) (S₁ : Square q q' e₁ e₂) (T₀ : Square p' p'' f₀ f₁) (T₁ : Square q' q'' f₁ f₂)
      → (S₀ ∙v T₀) ∙h (S₁ ∙v T₁) ≡ (S₀ ∙h S₁) ∙v (T₀ ∙h T₁)
    ∙v-∙h S₀ S₁ T₀ T₁ = sorry -- TODO: interchange of ∙v and ∙h (∙v-∙h)

  module _ {d d' d'' : A} {r : c ≡ d} {r' : c' ≡ d'} {r'' : c'' ≡ d''} {e₃ : d ≡ d'} {f₃ : d' ≡ d''} where

    opaque

      ∙v-∙∙ : (S₀ : Square p p' e₀ e₁) (S₁ : Square q q' e₁ e₂) (S₂ : Square r r' e₂ e₃)
        (T₀ : Square p' p'' f₀ f₁) (T₁ : Square q' q'' f₁ f₂) (T₂ : Square r' r'' f₂ f₃)
        → (λ k → (S₀ ∙v T₀) k ∙∙ (S₁ ∙v T₁) k ∙∙ (S₂ ∙v T₂) k)
        ≡ (λ k → S₀ k ∙∙ S₁ k ∙∙ S₂ k) ∙v (λ k → T₀ k ∙∙ T₁ k ∙∙ T₂ k)
      ∙v-∙∙ S₀ S₁ S₂ T₀ T₁ T₂ = sorry -- TODO: interchange of ∙v and pointwise ∙∙ (∙v-∙∙)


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
  □worm-refl p q r s .S₀ = ⬭refl₀₁₁₀ p
  □worm-refl p q r s .S₁ = ⬭refl₀₁₁₀ q
  □worm-refl p q r s .S₂ = ⬭refl₀₁₁₀ r
  □worm-refl p q r s .S₃ = ⬭refl₀₁₁₀ s

  □worm-sym : □Wormhole p q r s p' q' r' s' → □Wormhole p' q' r' s' p q r s
  □worm-sym W .e₀ = sym (W .e₀)
  □worm-sym W .e₁ = sym (W .e₁)
  □worm-sym W .e₂ = sym (W .e₂)
  □worm-sym W .e₃ = sym (W .e₃)
  □worm-sym W .S₀ = symP (W .S₀)
  □worm-sym W .S₁ = symP (W .S₁)
  □worm-sym W .S₂ = symP (W .S₂)
  □worm-sym W .S₃ = symP (W .S₃)

  □worm-∙ : □Wormhole p q r s p' q' r' s' → □Wormhole p' q' r' s' p'' q'' r'' s''
    → □Wormhole p q r s p'' q'' r'' s''
  □worm-∙ W W' .e₀ = W .e₀ ∙ W' .e₀
  □worm-∙ W W' .e₁ = W .e₁ ∙ W' .e₁
  □worm-∙ W W' .e₂ = W .e₂ ∙ W' .e₂
  □worm-∙ W W' .e₃ = W .e₃ ∙ W' .e₃
  □worm-∙ W W' .S₀ = W .S₀ ∙v W' .S₀
  □worm-∙ W W' .S₁ = W .S₁ ∙v W' .S₁
  □worm-∙ W W' .S₂ = W .S₂ ∙v W' .S₂
  □worm-∙ W W' .S₃ = W .S₃ ∙v W' .S₃

  □-slide-faces : {A : Type ℓ} {a b c d a' b' c' d' : A} {p : a ≡ b} {q : b ≡ c} {r : d ≡ c} {s : a ≡ d}
    {p' : a' ≡ b'} {q' : b' ≡ c'} {r' : d' ≡ c'} {s' : a' ≡ d'}
    → □Wormhole p q r s p' q' r' s' → (i j k : I) → Partial (i ∨ ~ i ∨ j ∨ ~ j) A
  □-slide-faces W i j k (i = i0) = W .S₀ k j
  □-slide-faces W i j k (i = i1) = W .S₂ k j
  □-slide-faces W i j k (j = i0) = W .S₃ k i
  □-slide-faces W i j k (j = i1) = W .S₁ k i

  □-slide : □Wormhole p q r s p' q' r' s' → Square p r s q → Square p' r' s' q'
  □-slide W S i j = hcomp (□-slide-faces W i j) (S i j)

  opaque

    □-slide-fill : (W : □Wormhole p q r s p' q' r' s') (S : Square p r s q)
      → PathP (λ k → Square (W .S₀ k) (W .S₂ k) (W .S₃ k) (W .S₁ k)) S (□-slide W S)
    □-slide-fill W S k i j = hfill (□-slide-faces W i j) (inS (S i j)) k

    □-slide-uniq : (W : □Wormhole p q r s p' q' r' s') {S : Square p r s q} {S' : Square p' r' s' q'}
      → PathP (λ k → Square (W .S₀ k) (W .S₂ k) (W .S₃ k) (W .S₁ k)) S S'
      → □-slide W S ≡ S'
    □-slide-uniq W C = sorry -- TODO: uniqueness of the slide lid (□-slide-uniq)

    □-slide-refl : (S : Square p r s q) → □-slide (□worm-refl p q r s) S ≡ S
    □-slide-refl S = □-slide-uniq (□worm-refl _ _ _ _) (λ _ → S)

    □-slide-sym : (W : □Wormhole p q r s p' q' r' s') (S : Square p r s q)
      → □-slide (□worm-sym W) (□-slide W S) ≡ S
    □-slide-sym W S = sorry -- TODO: slide back along the reversed wormhole (□-slide-sym)

    □-slide≃ : □Wormhole p q r s p' q' r' s' → Square p r s q ≃ Square p' r' s' q'
    □-slide≃ W = isoEquiv (□-slide W) (□-slide (□worm-sym W)) (□-slide-sym (□worm-sym W) , □-slide-sym W)

    □-slide-∙ : (W : □Wormhole p q r s p' q' r' s') (W' : □Wormhole p' q' r' s' p'' q'' r'' s'')
      (S : Square p r s q)
      → □-slide (□worm-∙ W W') S ≡ □-slide W' (□-slide W S)
    □-slide-∙ W W' S = sorry -- TODO: slide along stacked side squares (□-slide-∙)

  opaque

    □≡ : Bigon p p' → Bigon q q' → Bigon r r' → Bigon s s' → Square p r s q → Square p' r' s' q'
    □≡ B₀ B₁ B₂ B₃ = □-slide (□worm B₀ B₁ B₂ B₃)


record ⬭Wormhole {ℓ} {A : Type ℓ} {a b a' b' : A} (p q : a ≡ b) (p' q' : a' ≡ b') : Type ℓ where
  constructor ⬭worm
  field
    {e₀} : a ≡ a'
    {e₁} : b ≡ b'
    S₀ : Square p p' e₀ e₁
    S₁ : Square q q' e₀ e₁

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
  ⬭worm-refl p q .S₀ = ⬭refl₀₁₁₀ p
  ⬭worm-refl p q .S₁ = ⬭refl₀₁₁₀ q

  ⬭worm-sym : ⬭Wormhole p q p' q' → ⬭Wormhole p' q' p q
  ⬭worm-sym W .e₀ = sym (W .e₀)
  ⬭worm-sym W .e₁ = sym (W .e₁)
  ⬭worm-sym W .S₀ = symP (W .S₀)
  ⬭worm-sym W .S₁ = symP (W .S₁)

  ⬭worm-∙ : ⬭Wormhole p q p' q' → ⬭Wormhole p' q' p'' q'' → ⬭Wormhole p q p'' q''
  ⬭worm-∙ W W' .e₀ = W .e₀ ∙ W' .e₀
  ⬭worm-∙ W W' .e₁ = W .e₁ ∙ W' .e₁
  ⬭worm-∙ W W' .S₀ = W .S₀ ∙v W' .S₀
  ⬭worm-∙ W W' .S₁ = W .S₁ ∙v W' .S₁

  ⬭₀₁₁₀worm : ⬭Wormhole p q p' q' → □Wormhole p refl q refl p' refl q' refl
  ⬭₀₁₁₀worm W .e₀ = W .e₀
  ⬭₀₁₁₀worm W .e₁ = W .e₁
  ⬭₀₁₁₀worm W .e₂ = W .e₁
  ⬭₀₁₁₀worm W .e₃ = W .e₀
  ⬭₀₁₁₀worm W .S₀ = W .S₀
  ⬭₀₁₁₀worm W .S₁ = ⬭refl₀₀₁₁ (W .e₁)
  ⬭₀₁₁₀worm W .S₂ = W .S₁
  ⬭₀₁₁₀worm W .S₃ = ⬭refl₀₀₁₁ (W .e₀)

  ⬭-slide : ⬭Wormhole p q p' q' → Bigon p q → Bigon p' q'
  ⬭-slide W = □-slide (⬭₀₁₁₀worm W)

  opaque

    ⬭-slide-fill : (W : ⬭Wormhole p q p' q') (B : Bigon p q)
      → PathP (λ k → W .S₀ k ≡ W .S₁ k) B (⬭-slide W B)
    ⬭-slide-fill W = □-slide-fill (⬭₀₁₁₀worm W)

    ⬭-slide-uniq : (W : ⬭Wormhole p q p' q') {B : Bigon p q} {B' : Bigon p' q'}
      → PathP (λ k → W .S₀ k ≡ W .S₁ k) B B'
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

  opaque

    ⬭≡ : Bigon p p' → Bigon q q' → Bigon p q → Bigon p' q'
    ⬭≡ B₀ B₁ = ⬭-slide (⬭worm B₀ B₁)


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
  □∙worm W .S₀ = W .S₀ ∙h W .S₁
  □∙worm W .S₁ = W .S₃ ∙h W .S₂

  opaque

    □∙worm-∙ : (W : □Wormhole p q r s p' q' r' s') (W' : □Wormhole p' q' r' s' p'' q'' r'' s'')
      → □∙worm (□worm-∙ W W') ≡ ⬭worm-∙ (□∙worm W) (□∙worm W')
    □∙worm-∙ W W' i .e₀ = W .e₀ ∙ W' .e₀
    □∙worm-∙ W W' i .e₁ = W .e₂ ∙ W' .e₂
    □∙worm-∙ W W' i .S₀ = ∙v-∙h (W .S₀) (W .S₁) (W' .S₀) (W' .S₁) i
    □∙worm-∙ W W' i .S₁ = ∙v-∙h (W .S₃) (W .S₂) (W' .S₃) (W' .S₂) i

  □∙-slide : □Wormhole p q r s p' q' r' s' → Square∙ p q r s → Square∙ p' q' r' s'
  □∙-slide W = ⬭-slide (□∙worm W)

  opaque

    □∙-slide-fill : (W : □Wormhole p q r s p' q' r' s') (S : Square∙ p q r s)
      → PathP (λ k → W .S₀ k ∙ W .S₁ k ≡ W .S₃ k ∙ W .S₂ k) S (□∙-slide W S)
    □∙-slide-fill W = ⬭-slide-fill (□∙worm W)

    □∙-slide-uniq : (W : □Wormhole p q r s p' q' r' s') {S : Square∙ p q r s} {S' : Square∙ p' q' r' s'}
      → PathP (λ k → W .S₀ k ∙ W .S₁ k ≡ W .S₃ k ∙ W .S₂ k) S S'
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

  opaque

    □∙≡ : Bigon p p' → Bigon q q' → Bigon r r' → Bigon s s' → Square∙ p q r s → Square∙ p' q' r' s'
    □∙≡ B₀ B₁ B₂ B₃ = □∙-slide (□worm B₀ B₁ B₂ B₃)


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
    S₀ : Square p p' e₀ e₁
    S₁ : Square q q' e₁ e₂
    S₂ : Square r r' e₂ e₃
    S₃ : Square s s' e₄ e₃
    S₄ : Square t t' e₅ e₄
    S₅ : Square u u' e₀ e₅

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
  ⬡worm-refl p q r s t u .S₀ = ⬭refl₀₁₁₀ p
  ⬡worm-refl p q r s t u .S₁ = ⬭refl₀₁₁₀ q
  ⬡worm-refl p q r s t u .S₂ = ⬭refl₀₁₁₀ r
  ⬡worm-refl p q r s t u .S₃ = ⬭refl₀₁₁₀ s
  ⬡worm-refl p q r s t u .S₄ = ⬭refl₀₁₁₀ t
  ⬡worm-refl p q r s t u .S₅ = ⬭refl₀₁₁₀ u

  ⬡worm-sym : ⬡Wormhole p q r s t u p' q' r' s' t' u' → ⬡Wormhole p' q' r' s' t' u' p q r s t u
  ⬡worm-sym W .e₀ = sym (W .e₀)
  ⬡worm-sym W .e₁ = sym (W .e₁)
  ⬡worm-sym W .e₂ = sym (W .e₂)
  ⬡worm-sym W .e₃ = sym (W .e₃)
  ⬡worm-sym W .e₄ = sym (W .e₄)
  ⬡worm-sym W .e₅ = sym (W .e₅)
  ⬡worm-sym W .S₀ = symP (W .S₀)
  ⬡worm-sym W .S₁ = symP (W .S₁)
  ⬡worm-sym W .S₂ = symP (W .S₂)
  ⬡worm-sym W .S₃ = symP (W .S₃)
  ⬡worm-sym W .S₄ = symP (W .S₄)
  ⬡worm-sym W .S₅ = symP (W .S₅)

  ⬡worm-∙ : ⬡Wormhole p q r s t u p' q' r' s' t' u' → ⬡Wormhole p' q' r' s' t' u' p'' q'' r'' s'' t'' u''
    → ⬡Wormhole p q r s t u p'' q'' r'' s'' t'' u''
  ⬡worm-∙ W W' .e₀ = W .e₀ ∙ W' .e₀
  ⬡worm-∙ W W' .e₁ = W .e₁ ∙ W' .e₁
  ⬡worm-∙ W W' .e₂ = W .e₂ ∙ W' .e₂
  ⬡worm-∙ W W' .e₃ = W .e₃ ∙ W' .e₃
  ⬡worm-∙ W W' .e₄ = W .e₄ ∙ W' .e₄
  ⬡worm-∙ W W' .e₅ = W .e₅ ∙ W' .e₅
  ⬡worm-∙ W W' .S₀ = W .S₀ ∙v W' .S₀
  ⬡worm-∙ W W' .S₁ = W .S₁ ∙v W' .S₁
  ⬡worm-∙ W W' .S₂ = W .S₂ ∙v W' .S₂
  ⬡worm-∙ W W' .S₃ = W .S₃ ∙v W' .S₃
  ⬡worm-∙ W W' .S₄ = W .S₄ ∙v W' .S₄
  ⬡worm-∙ W W' .S₅ = W .S₅ ∙v W' .S₅

  ⬡∙worm : ⬡Wormhole p q r s t u p' q' r' s' t' u'
    → ⬭Wormhole (p ∙ q ∙ r) (u ∙ t ∙ s) (p' ∙ q' ∙ r') (u' ∙ t' ∙ s')
  ⬡∙worm W .e₀ = W .e₀
  ⬡∙worm W .e₁ = W .e₃
  ⬡∙worm W .S₀ = W .S₀ ∙h (W .S₁ ∙h W .S₂)
  ⬡∙worm W .S₁ = W .S₅ ∙h (W .S₄ ∙h W .S₃)

  opaque

    ⬡∙worm-∙ : (W : ⬡Wormhole p q r s t u p' q' r' s' t' u')
      (W' : ⬡Wormhole p' q' r' s' t' u' p'' q'' r'' s'' t'' u'')
      → ⬡∙worm (⬡worm-∙ W W') ≡ ⬭worm-∙ (⬡∙worm W) (⬡∙worm W')
    ⬡∙worm-∙ W W' i .e₀ = W .e₀ ∙ W' .e₀
    ⬡∙worm-∙ W W' i .e₁ = W .e₃ ∙ W' .e₃
    ⬡∙worm-∙ W W' i .S₀ =
      ( ap ((W .S₀ ∙v W' .S₀) ∙h_) (∙v-∙h (W .S₁) (W .S₂) (W' .S₁) (W' .S₂))
      ∙ ∙v-∙h (W .S₀) (W .S₁ ∙h W .S₂) (W' .S₀) (W' .S₁ ∙h W' .S₂) ) i
    ⬡∙worm-∙ W W' i .S₁ =
      ( ap ((W .S₅ ∙v W' .S₅) ∙h_) (∙v-∙h (W .S₄) (W .S₃) (W' .S₄) (W' .S₃))
      ∙ ∙v-∙h (W .S₅) (W .S₄ ∙h W .S₃) (W' .S₅) (W' .S₄ ∙h W' .S₃) ) i

  ⬡∙∙worm : ⬡Wormhole p q r s t u p' q' r' s' t' u'
    → ⬭Wormhole (p ∙∙ q ∙∙ r) (u ∙∙ t ∙∙ s) (p' ∙∙ q' ∙∙ r') (u' ∙∙ t' ∙∙ s')
  ⬡∙∙worm W .e₀ = W .e₀
  ⬡∙∙worm W .e₁ = W .e₃
  ⬡∙∙worm W .S₀ k = W .S₀ k ∙∙ W .S₁ k ∙∙ W .S₂ k
  ⬡∙∙worm W .S₁ k = W .S₅ k ∙∙ W .S₄ k ∙∙ W .S₃ k

  opaque

    ⬡∙∙worm-∙ : (W : ⬡Wormhole p q r s t u p' q' r' s' t' u')
      (W' : ⬡Wormhole p' q' r' s' t' u' p'' q'' r'' s'' t'' u'')
      → ⬡∙∙worm (⬡worm-∙ W W') ≡ ⬭worm-∙ (⬡∙∙worm W) (⬡∙∙worm W')
    ⬡∙∙worm-∙ W W' i .e₀ = W .e₀ ∙ W' .e₀
    ⬡∙∙worm-∙ W W' i .e₁ = W .e₃ ∙ W' .e₃
    ⬡∙∙worm-∙ W W' i .S₀ = ∙v-∙∙ (W .S₀) (W .S₁) (W .S₂) (W' .S₀) (W' .S₁) (W' .S₂) i
    ⬡∙∙worm-∙ W W' i .S₁ = ∙v-∙∙ (W .S₅) (W .S₄) (W .S₃) (W' .S₅) (W' .S₄) (W' .S₃) i

  ⬡₀₁₃₄worm : ⬡Wormhole p q r s t u p' q' r' s' t' u'
    → □Wormhole p (q ∙ r) s (u ∙ t) p' (q' ∙ r') s' (u' ∙ t')
  ⬡₀₁₃₄worm W .e₀ = W .e₀
  ⬡₀₁₃₄worm W .e₁ = W .e₁
  ⬡₀₁₃₄worm W .e₂ = W .e₃
  ⬡₀₁₃₄worm W .e₃ = W .e₄
  ⬡₀₁₃₄worm W .S₀ = W .S₀
  ⬡₀₁₃₄worm W .S₁ = W .S₁ ∙h W .S₂
  ⬡₀₁₃₄worm W .S₂ = W .S₃
  ⬡₀₁₃₄worm W .S₃ = W .S₅ ∙h W .S₄

  ⬡∙-slide : ⬡Wormhole p q r s t u p' q' r' s' t' u' → Hexagon∙ p q r s t u → Hexagon∙ p' q' r' s' t' u'
  ⬡∙-slide W = ⬭-slide (⬡∙worm W)

  opaque

    ⬡∙-slide-fill : (W : ⬡Wormhole p q r s t u p' q' r' s' t' u') (H : Hexagon∙ p q r s t u)
      → PathP (λ k → W .S₀ k ∙ W .S₁ k ∙ W .S₂ k ≡ W .S₅ k ∙ W .S₄ k ∙ W .S₃ k) H (⬡∙-slide W H)
    ⬡∙-slide-fill W = ⬭-slide-fill (⬡∙worm W)

    ⬡∙-slide-uniq : (W : ⬡Wormhole p q r s t u p' q' r' s' t' u')
      {H : Hexagon∙ p q r s t u} {H' : Hexagon∙ p' q' r' s' t' u'}
      → PathP (λ k → W .S₀ k ∙ W .S₁ k ∙ W .S₂ k ≡ W .S₅ k ∙ W .S₄ k ∙ W .S₃ k) H H'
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

  opaque

    ⬡∙≡ : Bigon p p' → Bigon q q' → Bigon r r' → Bigon s s' → Bigon t t' → Bigon u u'
      → Hexagon∙ p q r s t u → Hexagon∙ p' q' r' s' t' u'
    ⬡∙≡ B₀ B₁ B₂ B₃ B₄ B₅ = ⬡∙-slide (⬡worm B₀ B₁ B₂ B₃ B₄ B₅)

  ⬡∙∙-slide : ⬡Wormhole p q r s t u p' q' r' s' t' u' → Hexagon∙∙ p q r s t u → Hexagon∙∙ p' q' r' s' t' u'
  ⬡∙∙-slide W = ⬭-slide (⬡∙∙worm W)

  opaque

    ⬡∙∙-slide-fill : (W : ⬡Wormhole p q r s t u p' q' r' s' t' u') (H : Hexagon∙∙ p q r s t u)
      → PathP (λ k → (W .S₀ k ∙∙ W .S₁ k ∙∙ W .S₂ k) ≡ (W .S₅ k ∙∙ W .S₄ k ∙∙ W .S₃ k)) H (⬡∙∙-slide W H)
    ⬡∙∙-slide-fill W = ⬭-slide-fill (⬡∙∙worm W)

    ⬡∙∙-slide-uniq : (W : ⬡Wormhole p q r s t u p' q' r' s' t' u')
      {H : Hexagon∙∙ p q r s t u} {H' : Hexagon∙∙ p' q' r' s' t' u'}
      → PathP (λ k → (W .S₀ k ∙∙ W .S₁ k ∙∙ W .S₂ k) ≡ (W .S₅ k ∙∙ W .S₄ k ∙∙ W .S₃ k)) H H'
      → ⬡∙∙-slide W H ≡ H'
    ⬡∙∙-slide-uniq W = ⬭-slide-uniq (⬡∙∙worm W)

    ⬡∙∙-slide-refl : (H : Hexagon∙∙ p q r s t u) → ⬡∙∙-slide (⬡worm-refl p q r s t u) H ≡ H
    ⬡∙∙-slide-refl = ⬭-slide-refl

    ⬡∙∙-slide-sym : (W : ⬡Wormhole p q r s t u p' q' r' s' t' u') (H : Hexagon∙∙ p q r s t u)
      → ⬡∙∙-slide (⬡worm-sym W) (⬡∙∙-slide W H) ≡ H
    ⬡∙∙-slide-sym W = ⬭-slide-sym (⬡∙∙worm W)

    ⬡∙∙-slide≃ : ⬡Wormhole p q r s t u p' q' r' s' t' u' → Hexagon∙∙ p q r s t u ≃ Hexagon∙∙ p' q' r' s' t' u'
    ⬡∙∙-slide≃ W = ⬭-slide≃ (⬡∙∙worm W)

    ⬡∙∙-slide-∙ : (W : ⬡Wormhole p q r s t u p' q' r' s' t' u')
      (W' : ⬡Wormhole p' q' r' s' t' u' p'' q'' r'' s'' t'' u'') (H : Hexagon∙∙ p q r s t u)
      → ⬡∙∙-slide (⬡worm-∙ W W') H ≡ ⬡∙∙-slide W' (⬡∙∙-slide W H)
    ⬡∙∙-slide-∙ W W' H = ap (flip ⬭-slide H) (⬡∙∙worm-∙ W W') ∙ ⬭-slide-∙ (⬡∙∙worm W) (⬡∙∙worm W') H

  opaque

    ⬡∙∙≡ : Bigon p p' → Bigon q q' → Bigon r r' → Bigon s s' → Bigon t t' → Bigon u u'
      → Hexagon∙∙ p q r s t u → Hexagon∙∙ p' q' r' s' t' u'
    ⬡∙∙≡ B₀ B₁ B₂ B₃ B₄ B₅ = ⬡∙∙-slide (⬡worm B₀ B₁ B₂ B₃ B₄ B₅)
