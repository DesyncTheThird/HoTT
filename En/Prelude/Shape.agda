module En.Prelude.Shape where

open import En.Prelude.Base public

private
  variable
    A : Type ℓ

--    ──p₀──→
-- a₀         b₁
--    ──q₁──→
--
⬭Shape : ∀ {ℓ} → Type ℓ → Type (ℓ-suc ℓ)
⬭Shape {ℓ} A = {a b : A} (p q : a ≡ b) → Type ℓ

Bigon : ⬭Shape A
Bigon p q = p ≡ q  -- (1,1) cell

-- b₁ ══════ b₁
-- ↑         ↑
-- p₀  ₀₁₁₀  q₁
-- │         │
-- a₀ ══════ a₀
--
Bigon₀₁₁₀ : ⬭Shape A
Bigon₀₁₁₀ p q = Square p q refl refl  -- 1 0 | 0 1
{-# DISPLAY Square p q refl refl = Bigon₀₁₁₀ p q #-}

-- a₀ ──p₀──→ b₁
-- ║          ║
-- ║   ₀₀₁₁   ║
-- ║          ║
-- a₀ ──q₁──→ b₁
--
Bigon₀₀₁₁ : ⬭Shape A
Bigon₀₀₁₁ p q = Square refl refl q p  -- 0 1 | 1 0
{-# DISPLAY Square refl refl q p = Bigon₀₀₁₁ p q #-}

-- b₁ ═══════ b₁
-- ↑          ║
-- p₀  ₀₁₁₁   ║
-- │          ║
-- a₀ ──q₁──→ b₁
--
Bigon₀₁₁₁ : ⬭Shape A
Bigon₀₁₁₁ p q = Square p refl q refl  -- 1 0 | 1 0
{-# DISPLAY Square p refl q refl = Bigon₀₁₁₁ p q #-}

-- a₀ ──p₀──→ b₁
-- ║          ↑
-- ║   ₀₀₁₀   q₁
-- ║          │
-- a₀ ═══════ a₀
--
Bigon₀₀₁₀ : ⬭Shape A
Bigon₀₀₁₀ p q = Square refl q refl p  -- 0 1 | 0 1
{-# DISPLAY Square refl q refl p = Bigon₀₀₁₀ p q #-}


--       b₁
--      ^  \
--     /    q₁
--    p₀  △  \
--   /        v
-- a₀ ──r₂───→ c₂
--
△Shape : ∀ {ℓ} → Type ℓ → Type (ℓ-suc ℓ)
△Shape {ℓ} A = {a b c : A} (p : a ≡ b) (q : b ≡ c) (r : a ≡ c) → Type ℓ

--       b₁
--      ^  \
--     /    q₁
--    p₀  ∙  \
--   /        v
-- a₀ ──r₂───→ c₂
--
Triangle∙ : △Shape A
Triangle∙ p q r = p ∙ q ≡ r  -- (2,1) cell

-- b₁ ──q₁──→ c₂
-- ↑          ↑
-- p₀  ₀₁₂₀   r₂
-- │          │
-- a₀ ═══════ a₀
--
Triangle₀₁₂₀ : △Shape A
Triangle₀₁₂₀ p q r = Square p r refl q  -- 1 1 | 0 1

-- a₀ ──r₂──→ c₂
-- ║          ↑
-- ║   ₀₀₂₁   q₁
-- ║          │
-- a₀ ──p₀──→ b₁
--
Triangle₀₀₂₁ : △Shape A
Triangle₀₀₂₁ p q r = Square refl q p r  -- 0 1 | 1 1

-- b₁ ──q₁──→ c₂
-- ↑          ║
-- p₀  ₀₁₂₂   ║
-- │          ║
-- a₀ ──r₂──→ c₂
--
Triangle₀₁₂₂ : △Shape A
Triangle₀₁₂₂ p q r = Square p refl r q  -- 1 1 | 1 0

-- c₂ ═══════ c₂
-- ↑          ↑
-- r₂  ₀₂₂₁   q₁
-- │          │
-- a₀ ──p₀──→ b₁
--
Triangle₀₂₂₁ : △Shape A
Triangle₀₂₂₁ p q r = Square r q p refl  -- 1 0 | 1 1


-- b₁ ──q₁──→ c₂
-- ↑          ↑
-- p₀   □     r₂
-- │          │
-- a₀ ──s₃──→ d₃
--
□Shape : ∀ {ℓ} → Type ℓ → Type (ℓ-suc ℓ)
□Shape {ℓ} A = {a b c d : A} (p : a ≡ b) (q : b ≡ c) (r : d ≡ c) (s : a ≡ d) → Type ℓ

-- b₁ ──q₁──→ c₂
-- ↑          ↑
-- p₀   ∙     r₂
-- │          │
-- a₀ ──s₃──→ d₃
--
Square∙ : □Shape A
Square∙ p q r s = p ∙ q ≡ s ∙ r  -- (2,2) cell

--    ──p₀──(b₁)──q₁──(c₂)──r₂⁻¹──→
-- a₀              ∙₀₃              d₃
--    ─────────────s₃─────────────→
--
Square∙₀₃ : □Shape A
Square∙₀₃ p q r s = p ∙ q ∙ sym r ≡ s  -- 3 | 1
{-# DISPLAY _≡_ (_∙_ p (_∙_ q (sym r))) s = Square∙₀₃ p q r s #-}

--    ──s₃⁻¹──(a₀)──p₀──(b₁)──q₁──→
-- d₃              ∙₃₂              c₂
--    ─────────────r₂─────────────→
--
Square∙₃₂ : □Shape A
Square∙₃₂ p q r s = sym s ∙ p ∙ q ≡ r  -- 3 | 1 from d
{-# DISPLAY _≡_ (_∙_ (sym s) (_∙_ p q)) r = Square∙₃₂ p q r s #-}

-- b₁ ───────q₁───────→ c₂
-- ↑                    ║
-- p₀       ₀₁₂₂        ║
-- │                    ║
-- a₀ ──s₃──(d₃)──r₂──→ c₂
--
Square₀₁₂₂ : □Shape A
Square₀₁₂₂ p q r s = Square p refl (s ∙ r) q  -- 1 1 | 2 0
{-# DISPLAY Square p refl (_∙_ s r) q = Square₀₁₂₂ p q r s #-}

-- b₁ ────────q₁────────→ c₂
-- ║                      ↑
-- ║         ₁₁₂₃         r₂
-- ║                      │
-- b₁ ──p₀⁻¹──(a₀)──s₃──→ d₃
--
Square₁₁₂₃ : □Shape A
Square₁₁₂₃ p q r s = Square refl r (sym p ∙ s) q  -- 0 1 | 2 1 from b
{-# DISPLAY Square refl r (_∙_ (sym p) s) q = Square₁₁₂₃ p q r s #-}

-- d₃ ──────r₂───────→ c₂
-- ↑                   ↑
-- p₀⁻¹ (a₀) s₃  ₁₃₂₁  q₁
-- │                   │
-- b₁ ════════════════ b₁
--
Square₁₃₂₁ : □Shape A
Square₁₃₂₁ p q r s = Square (sym p ∙ s) q refl r  -- 2 1 | 0 1 from b

-- d₃ ─────r₂──────→ c₂
-- ↑                 ↑
-- s₃     ₀₃₂₀       p₀ (b₁) q₁
-- │                 │
-- a₀ ══════════════ a₀
--
Square₀₃₂₀ : □Shape A
Square₀₃₂₀ p q r s = Square s (p ∙ q) refl r  -- 1 1 | 0 2

-- d₃ ════════════════ d₃
-- ↑                   ↑
-- s₃      ₀₃₃₁        q₁ (c₂) r₂⁻¹
-- │                   │
-- a₀ ──────p₀───────→ b₁
--
Square₀₃₃₁ : □Shape A
Square₀₃₃₁ p q r s = Square s (q ∙ sym r) p refl  -- 1 0 | 1 2

-- a₀ ──p₀──(b₁)──q₁──→ c₂
-- ║                    ↑
-- ║        ₀₀₂₃        r₂
-- ║                    │
-- a₀ ───────s₃───────→ d₃
--
Square₀₀₂₃ : □Shape A
Square₀₀₂₃ p q r s = Square refl r s (p ∙ q)  -- 0 2 | 1 1

-- b₁ ──q₁──(c₂)──r₂⁻¹──→ d₃
-- ↑                      ║
-- p₀        ₀₁₃₃         ║
-- │                      ║
-- a₀ ────────s₃────────→ d₃
--
Square₀₁₃₃ : □Shape A
Square₀₁₃₃ p q r s = Square p refl s (q ∙ sym r)  -- 1 2 | 1 0

--       b₁
--      ^  \
--     /    q₁
--    p₀     \
--   /        v
-- a₀          c₂
-- │     ⬠     ↑
-- t₄          r₂
-- ↓           │
-- e₄ ──s₃───→ d₃
--
⬠Shape : ∀ {ℓ} → Type ℓ → Type (ℓ-suc ℓ)
⬠Shape {ℓ} A = {a b c d e : A} (p : a ≡ b) (q : b ≡ c) (r : d ≡ c) (s : e ≡ d) (t : a ≡ e) → Type ℓ

--       b₁
--      ^  \
--     /    q₁
--    p₀     \
--   /        v
-- a₀          c₂
-- │    ∙∙     ↑
-- t₄          r₂
-- ↓           │
-- e₄ ──s₃───→ d₃
--
Pentagon∙∙ : ⬠Shape A
Pentagon∙∙ p q r s t = p ∙ q ≡ (t ∙∙ s ∙∙ r)  -- (2,3) cell

--       b₁
--      ^  \
--     /    q₁
--    p₀     \
--   /        v
-- a₀          c₂
-- │     ∙     ↑
-- t₄          r₂
-- ↓           │
-- e₄ ──s₃───→ d₃
--
Pentagon∙ : ⬠Shape A
Pentagon∙ p q r s t = p ∙ q ≡ t ∙ s ∙ r  -- (2,3) cell

-- b₁ ───────q₁───────→ c₂
-- ↑                    ↑
-- p₀       ₀₁₂₃        r₂
-- │                    │
-- a₀ ──t₄──(e₄)──s₃──→ d₃
⬠₀₁₂₃ : ⬠Shape A
⬠₀₁₂₃ p q r s t = Square p r (t ∙ s) q

-- d₃ ────r₂────→ c₂
-- ↑              ↑
-- t₄ ∙ s₃  ₀₃₂₁  q₁
-- │              │
-- a₀ ────p₀────→ b₁
--
⬠₀₃₂₁ : ⬠Shape A
⬠₀₃₂₁ p q r s t = Square (t ∙ s) q p r  -- 2 1 | 1 1

-- b₁ ────q₁────→ c₂
-- ↑              ↑
-- p₀    ₀₁₂₄     s₃ ∙ r₂
-- │              │
-- a₀ ────t₄────→ e₄
--
⬠₀₁₂₄ : ⬠Shape A
⬠₀₁₂₄ p q r s t = Square p (s ∙ r) t q  -- 1 2 | 1 1

-- c₂ ───r₂⁻¹───→ d₃
-- ↑              ↑
-- p₀ ∙ q₁  ₀₂₃₄  s₃
-- │              │
-- a₀ ────t₄────→ e₄
--
⬠₀₂₃₄ : ⬠Shape A
⬠₀₂₃₄ p q r s t = Square (p ∙ q) s t (sym r)  -- 2 1 | 1 1

--      b₁ ──q₁──→ c₂
--     ^             \
--    p₀              r₂
--   /                 v
-- a₀        ⬡          d₃
--   \                 ^
--    u₅              s₃
--     v             /
--      f₅ ──t₄──→ e₄
--
⬡Shape : ∀ {ℓ} → Type ℓ → Type (ℓ-suc ℓ)
⬡Shape {ℓ} A = {a b c d e f : A} (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (s : e ≡ d) (t : f ≡ e) (u : a ≡ f) → Type ℓ

--      b₁ ──q₁──→ c₂
--     ^             \
--    p₀              r₂
--   /                 v
-- a₀        ∙∙         d₃
--   \                 ^
--    u₅              s₃
--     v             /
--      f₅ ──t₄──→ e₄
--
Hexagon∙∙ : ⬡Shape A
Hexagon∙∙ p q r s t u = (p ∙∙ q ∙∙ r) ≡ (u ∙∙ t ∙∙ s)  -- (3,3) cell
{-# DISPLAY _≡_ (_∙∙_∙∙_ p q r) (_∙∙_∙∙_ u t s) = Hexagon∙∙ p q r s t u #-}

--      b₁ ──q₁──→ c₂
--     ^             \
--    p₀              r₂
--   /                 v
-- a₀        ∙          d₃
--   \                 ^
--    u₅              s₃
--     v             /
--      f₅ ──t₄──→ e₄
--
Hexagon∙ : ⬡Shape A
Hexagon∙ p q r s t u = p ∙ q ∙ r ≡ u ∙ t ∙ s  -- (3,3) cell
{-# DISPLAY _≡_ (_∙_ p (_∙_ q r)) (_∙_ u (_∙_ t s)) = Hexagon∙ p q r s t u #-}

-- c₂ ──r₂──(d₃)──s₃⁻¹──→ e₄
-- ↑                      ↑
-- q₁        ₁₂₄₅         t₄
-- │                      │
-- b₁ ──p₀⁻¹──(a₀)──u₅──→ f₅
--
Hexagon₁₂₄₅ : ⬡Shape A
Hexagon₁₂₄₅ p q r s t u = Square q t (sym p ∙ u) (r ∙ sym s)  -- 1 2 | 2 1 from b
{-# DISPLAY Square q t (_∙_ (sym p) u) (_∙_ r (sym s)) = Hexagon₁₂₄₅ p q r s t u #-}

-- f₅ ──────t₄───────→ e₄
-- ↑                   ↑
-- p₀⁻¹ (a₀) u₅  ₁₅₄₂  r₂ (d₃) s₃⁻¹
-- │                   │
-- b₁ ──────q₁───────→ c₂
--
Hexagon₁₅₄₂ : ⬡Shape A
Hexagon₁₅₄₂ p q r s t u = Square (sym p ∙ u) (r ∙ sym s) q t  -- 2 1 | 1 2 from b

-- b₁ ──q₁──(c₂)──r₂──→ d₃
-- ↑                    ↑
-- p₀       ₀₁₃₄        s₃
-- │                    │
-- a₀ ──u₅──(f₅)──t₄──→ e₄
--
Hexagon₀₁₃₄ : ⬡Shape A
Hexagon₀₁₃₄ p q r s t u = Square p s (u ∙ t) (q ∙ r)  -- 1 2 | 2 1
{-# DISPLAY Square p s (_∙_ u t) (_∙_ q r) = Hexagon₀₁₃₄ p q r s t u #-}

-- e₄ ─────s₃──────→ d₃
-- ↑                 ↑
-- u₅ (f₅) t₄  ₀₄₃₁  q₁ (c₂) r₂
-- │                 │
-- a₀ ─────p₀──────→ b₁
--
Hexagon₀₄₃₁ : ⬡Shape A
Hexagon₀₄₃₁ p q r s t u = Square (u ∙ t) (q ∙ r) p s  -- 2 1 | 1 2

-- c₂ ─────r₂──────→ d₃
-- ↑                 ↑
-- p₀ (b₁) q₁  ₀₂₃₅  t₄ (e₄) s₃
-- │                 │
-- a₀ ─────u₅──────→ f₅
--
Hexagon₀₂₃₅ : ⬡Shape A
Hexagon₀₂₃₅ p q r s t u = Square (p ∙ q) (t ∙ s) u r  -- 2 1 | 1 2
{-# DISPLAY Square (_∙_ p q) (_∙_ t s) u r = Hexagon₀₂₃₅ p q r s t u #-}

-- d₃ ────────s₃⁻¹─────────→ e₄
-- ↑                         ↑
-- p₀ (b₁) q₁ (c₂) r₂  ₀₃₄₅  t₄
-- │                         │
-- a₀ ─────────u₅──────────→ f₅
--
Hexagon₀₃₄₅ : ⬡Shape A
Hexagon₀₃₄₅ p q r s t u = Square (p ∙ q ∙ r) t u (sym s)  -- 3 1 | 1 1
{-# DISPLAY Square (_∙_ p (_∙_ q r)) t u (sym s) = Hexagon₀₃₄₅ p q r s t u #-}

-- d₃ ─────r₂⁻¹──────→ c₂
-- ↑                   ↑
-- u₅ ∙ t₄ ∙ s₃  ₀₃₂₁  q₁
-- │                   │
-- a₀ ──────p₀───────→ b₁
--
Hexagon₀₃₂₁ : ⬡Shape A
Hexagon₀₃₂₁ p q r s t u = Square (u ∙ t ∙ s) q p (sym r)  -- 3 1 | 1 1
{-# DISPLAY Square (_∙_ u (_∙_ t s)) q p (sym r) = Hexagon₀₃₂₁ p q r s t u #-}

-- b₁ ──────q₁───────→ c₂
-- ↑                   ↑
-- u₅⁻¹ (a₀) p₀  ₅₁₂₄  s₃ (d₃) r₂⁻¹
-- │                   │
-- f₅ ──────t₄───────→ e₄
--
Hexagon₅₁₂₄ : ⬡Shape A
Hexagon₅₁₂₄ p q r s t u = Square (sym u ∙ p) (s ∙ sym r) t q  -- 2 1 | 1 2 from f
{-# DISPLAY Square (_∙_ (sym u) p) (_∙_ s (sym r)) t q = Hexagon₅₁₂₄ p q r s t u #-}

-- d₃ ────s₃⁻¹─────→ e₄
-- ↑                 ↑
-- q₁ (c₂) r₂  ₁₃₄₀  u₅ (f₅) t₄
-- │                 │
-- b₁ ────p₀⁻¹─────→ a₀
--
Hexagon₁₃₄₀ : ⬡Shape A
Hexagon₁₃₄₀ p q r s t u = Square (q ∙ r) (u ∙ t) (sym p) (sym s)  -- 2 1 | 1 2 from b
{-# DISPLAY Square (_∙_ q r) (_∙_ u t) (sym p) (sym s) = Hexagon₁₃₄₀ p q r s t u #-}

-- f₅ ──t₄──(e₄)──s₃──→ d₃
-- ↑                    ↑
-- u₅       ₀₅₃₂        r₂
-- │                    │
-- a₀ ──p₀──(b₁)──q₁──→ c₂
--
Hexagon₀₅₃₂ : ⬡Shape A
Hexagon₀₅₃₂ p q r s t u = Square u r (p ∙ q) (t ∙ s)  -- 2 1 | 1 2
{-# DISPLAY Square u r (_∙_ p q) (_∙_ t s) = Hexagon₀₅₃₂ p q r s t u #-}


--      a₀ ──p₀──→ b₁
--     ^             \
--    u₅⁻¹            q₁
--   /                 v
-- f₅      ₅₀₁₂₃₄       c₂
--   \                 ^
--    t₄              r₂⁻¹
--     v             /
--      e₄ ──s₃──→ d₃
--
Hexagon∙₅₀₁₂₃₄ : ⬡Shape A
Hexagon∙₅₀₁₂₃₄ p q r s t u = Hexagon∙ (sym u) p q (sym r) s t

--      a₀ ══════ a₀
--     /            \
--    /              p₀
--   /                v
-- a₀     ₀₀₀₁₁₁       b₁
--   \                /
--    q₁             /
--     v            /
--      b₁ ══════ b₁
--
Bigon₀₀₀₁₁₁ : ⬭Shape A
Bigon₀₀₀₁₁₁ p q = Hexagon∙∙ refl refl p refl refl q


--      b₁ ──q₁──→ c₂ ──r₂──→ d₃
--     ^                        \
--    p₀                         s₃
--   /                            v
-- a₀             4+4              e₄
--   \                            ^
--    w₇                         t₄
--     v                        /
--      h₇ ──v₆──→ g₆ ──u₅──→ f₅
--
OctShape : ∀ {ℓ} → Type ℓ → Type (ℓ-suc ℓ)
OctShape {ℓ} A = {a b c d e f g h : A} (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (s : d ≡ e) (t : f ≡ e) (u : g ≡ f) (v : h ≡ g) (w : a ≡ h) → Type ℓ

--      b₁ ──q₁──→ c₂ ──r₂──→ d₃
--     ^                        \
--    p₀                         s₃
--   /                            v
-- a₀             ∙∙               e₄
--   \                            ^
--    w₇                         t₄
--     v                        /
--      h₇ ──v₆──→ g₆ ──u₅──→ f₅
--
Octagon∙∙ : OctShape A
Octagon∙∙ p q r s t u v w = p ∙ (q ∙∙ r ∙∙ s) ≡ w ∙ (v ∙∙ u ∙∙ t)  -- (4,4) cell
{-# DISPLAY _≡_ (_∙_ p (_∙∙_∙∙_ q r s)) (_∙_ w (_∙∙_∙∙_ v u t)) = Octagon∙∙ p q r s t u v w #-}

-- h₇ ──v₆──(g₆)──u₅──(f₅)──t₄──→ e₄
-- ↑                              ↑
-- w₇            ₀₇₄₃             s₃
-- │                              │
-- a₀ ──p₀──(b₁)──q₁──(c₂)──r₂──→ d₃
--
Octagon∙₀₇₄₃ : OctShape A
Octagon∙₀₇₄₃ p q r s t u v w = Square w s (p ∙ q ∙ r) (v ∙ u ∙ t)  -- (4,4) cell

-- d₃ ─────────s₃──────────→ e₄
-- ↑                         ↑
-- p₀ (b₁) q₁ (c₂) r₂  ₀₃₄₇  v₆ (g₆) u₅ (f₅) t₄
-- │                         │
-- a₀ ─────────w₇──────────→ h₇
--
Octagon∙₀₃₄₇ : OctShape A
Octagon∙₀₃₄₇ p q r s t u v w = Square (p ∙ q ∙ r) (v ∙ u ∙ t) w s  -- (4,4) cell
