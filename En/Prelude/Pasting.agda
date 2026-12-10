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

module _ {a b c d e f g h : A}
  {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : e ≡ d} {t : f ≡ e} {u : a ≡ f}
  {v : c ≡ g} {x : g ≡ h} {w : d ≡ h} where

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
  H ⬡₂□ S =
    □-slide (□worm (⬭→⬭₀₀₁₁ (assoc p q v)) (⬭refl₀₀₁₁ x)
                   (⬭→⬭₀₀₁₁ (assoc t s w)) (⬭refl₀₀₁₁ u))
            (⬡∙→⬡₀₂₃₅ (⬡→⬡∙ H) □∙₁□ S)

module _ {a b c d e f : A}
  {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : e ≡ d} {t : f ≡ e} {u : a ≡ f} where

  ⬡-ap : ∀ {ℓ'} {B : Type ℓ'} (g : A → B) → Hexagon p q r s t u
    → Hexagon (ap g p) (ap g q) (ap g r) (ap g s) (ap g t) (ap g u)
  ⬡-ap g H .⬡₌ = ap g (H .⬡₌)
  ⬡-ap g H .⬡₁ = □-ap g (H .⬡₁)
  ⬡-ap g H .⬡₂ = □-ap g (H .⬡₂)
