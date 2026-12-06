module En.Prelude.Hexagon where

open import En.Prelude.Pentagon public

private
  variable
    A : Type ℓ


module _ {a b c d e f : A}
  {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : e ≡ d} {t : f ≡ e} {u : a ≡ f} where
  opaque

    ⬡∙→⬡∙∙ : Hexagon∙ p q r s t u → Hexagon∙∙ p q r s t u
    ⬡∙→⬡∙∙ H = doubleCompPath≡compPath p q r ∙ H ∙ sym (doubleCompPath≡compPath u t s)

    ⬡∙∙→⬡∙ : Hexagon∙∙ p q r s t u → Hexagon∙ p q r s t u
    ⬡∙∙→⬡∙ H = sym (doubleCompPath≡compPath p q r) ∙ H ∙ doubleCompPath≡compPath u t s

    ⬡∙→⬡₀₁₃₄ : Hexagon∙ p q r s t u → Hexagon₀₁₃₄ p q r s t u
    ⬡∙→⬡₀₁₃₄ H = flipSquare (compPath→Square (H ∙ assoc u t s))

    ⬡₀₁₃₄→⬡∙ : Hexagon₀₁₃₄ p q r s t u → Hexagon∙ p q r s t u
    ⬡₀₁₃₄→⬡∙ H = Square→compPath (flipSquare H) ∙ sym (assoc u t s)

    ⬡∙→⬡₀₂₃₅ : Hexagon∙ p q r s t u → Hexagon₀₂₃₅ p q r s t u
    ⬡∙→⬡₀₂₃₅ H = compPath→Square (sym H ∙ assoc p q r)

    ⬡₀₂₃₅→⬡∙ : Hexagon₀₂₃₅ p q r s t u → Hexagon∙ p q r s t u
    ⬡₀₂₃₅→⬡∙ H = assoc p q r ∙ sym (Square→compPath H)

    ⬡∙→⬡₀₃₄₅ : Hexagon∙ p q r s t u → Hexagon₀₃₄₅ p q r s t u
    ⬡∙→⬡₀₃₄₅ H = flipSquare (compPath→Square
      (ap (_∙ sym s) H ∙ sym (assoc u (t ∙ s) (sym s))
      ∙ ap (u ∙_) (sym (assoc t s (sym s)) ∙ ap (t ∙_) (rCancel s) ∙ sym (rUnit t))))

    -- b₁ ──q₁──(c₂)──r₂──→ d₃       b₁ ──────q₁───────→ c₂
    -- ↑                    ↑        ↑                   ↑
    -- p₀       ₀₁₃₄        s₃   ↦   u₅⁻¹ (a₀) p₀  ₅₁₂₄  s₃ (d₃) r₂⁻¹
    -- │                    │        │                   │
    -- a₀ ──u₅──(f₅)──t₄──→ e₄       f₅ ──────t₄───────→ e₄
    --
    ⬡₀₁₃₄→⬡₅₁₂₄ : Hexagon₀₁₃₄ p q r s t u → Hexagon₅₁₂₄ p q r s t u
    ⬡₀₁₃₄→⬡₅₁₂₄ = □-slide (□worm (compPath-filler' (sym u) p) (symP (compPath-filler q r))
      (compPath-filler s (sym r)) (symP (compPath-filler' u t)))

    ⬡₀₄₃₁→⬡₅₁₂₄ : Hexagon₀₄₃₁ p q r s t u → Hexagon₅₁₂₄ p q r s t u
    ⬡₀₄₃₁→⬡₅₁₂₄ H = ⬡₀₁₃₄→⬡₅₁₂₄ (flipSquare H)

    -- b₁ ──q₁──(c₂)──r₂──→ d₃       c₂ ──r₂──(d₃)──s₃⁻¹──→ e₄
    -- ↑                    ↑        ↑                      ↑
    -- p₀       ₀₁₃₄        s₃   ↦   q₁        ₁₂₄₅         t₄
    -- │                    │        │                      │
    -- a₀ ──u₅──(f₅)──t₄──→ e₄       b₁ ──p₀⁻¹──(a₀)──u₅──→ f₅
    --
    ⬡₀₁₃₄→⬡₁₂₄₅ : Hexagon₀₁₃₄ p q r s t u → Hexagon₁₂₄₅ p q r s t u
    ⬡₀₁₃₄→⬡₁₂₄₅ H = □-rot₁ (□-slide (□worm (λ k j → compPath-filler (sym p) u k (~ j))
      (symP (compPath-filler q r)) (λ k j → compPath-filler' r (sym s) k (~ j))
      (symP (compPath-filler' u t))) H)

    -- b₁ ──q₁──(c₂)──r₂──→ d₃       d₃ ────s₃⁻¹─────→ e₄
    -- ↑                    ↑        ↑                 ↑
    -- p₀       ₀₁₃₄        s₃   ↦   q₁ (c₂) r₂  ₁₃₄₀  u₅ (f₅) t₄
    -- │                    │        │                 │
    -- a₀ ──u₅──(f₅)──t₄──→ e₄       b₁ ────p₀⁻¹─────→ a₀
    --
    ⬡₀₁₃₄→⬡₁₃₄₀ : Hexagon₀₁₃₄ p q r s t u → Hexagon₁₃₄₀ p q r s t u
    ⬡₀₁₃₄→⬡₁₃₄₀ H = □-symᵢ (flipSquare H)

    ⬡∙→⬡₁₂₄₅ : Hexagon∙ p q r s t u → Hexagon₁₂₄₅ p q r s t u
    ⬡∙→⬡₁₂₄₅ = ⬡₀₁₃₄→⬡₁₂₄₅ ∘ ⬡∙→⬡₀₁₃₄

    ⬡∙→⬡₁₃₄₀ : Hexagon∙ p q r s t u → Hexagon₁₃₄₀ p q r s t u
    ⬡∙→⬡₁₃₄₀ = ⬡₀₁₃₄→⬡₁₃₄₀ ∘ ⬡∙→⬡₀₁₃₄

module _ {a b c d e f : A}
  {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : e ≡ d} {t : f ≡ e} {u : a ≡ f} where
  opaque

    --      b₁ ──q₁──→ c₂                 a₁ ──p₀──→ b₂
    --     ^             \               ^             \
    --    p₀              r₂            u₅⁻¹            q₁
    --   /                 v           /                 v
    -- a₀        ⬡          d₃   ↦   f₀        ⬡          c₃
    --   \                 ^           \                 ^
    --    u₅              s₃            t₄              r₂⁻¹
    --     v             /               v             /
    --      f₅ ──t₄──→ e₄                 e₅ ──s₃──→ d₄
    --
    ⬡∙→⬡∙₅₀₁₂₃₄ : Hexagon∙ p q r s t u → Hexagon∙₅₀₁₂₃₄ p q r s t u
    ⬡∙→⬡∙₅₀₁₂₃₄ = ⬡₀₁₃₄→⬡∙ ∘ □-rot₃ ∘ ⬡∙→⬡₀₂₃₅

module _ where

  private
    variable
      a b c d e f : A
      a' b' c' d' e' f' : A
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

  ⬡∙→⬡₀₁₃₄-slide : (W : ⬡Wormhole p q r s t u p' q' r' s' t' u') (H : Hexagon∙ p q r s t u)
    → ⬡∙→⬡₀₁₃₄ {p = p'} {q'} {r'} {s'} {t'} {u'} (⬡∙-slide W H)
    ≡ □-slide (⬡₀₁₃₄worm W) (⬡∙→⬡₀₁₃₄ {p = p} {q = q} {r = r} {s = s} {t = t} {u = u} H)
  ⬡∙→⬡₀₁₃₄-slide W H = sorry -- TODO: ⬡∙→⬡₀₁₃₄ is natural in the wormhole (⬡∙→⬡₀₁₃₄-slide)
