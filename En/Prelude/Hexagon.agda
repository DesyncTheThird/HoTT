module En.Prelude.Hexagon where

open import En.Prelude.Pentagon public

private
  variable
    A : Type ℓ


module _ {a b c d e f : A}
  {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : e ≡ d} {t : f ≡ e} {u : a ≡ f} where
  opaque

    --      b₁ ──q₁──→ c₂                 b₁ ──q₁──→ c₂
    --     ^             \               ^             \
    --    p₀              r₂            p₀              r₂
    --   /                 v           /                 v
    -- a₀        ∙          d₃   ↦   a₀        ∙∙         d₃
    --   \                 ^           \                 ^
    --    u₅              s₃            u₅              s₃
    --     v             /               v             /
    --      f₅ ──t₄──→ e₄                 f₅ ──t₄──→ e₄
    --
    ⬡∙→⬡∙∙ : Hexagon∙ p q r s t u → Hexagon∙∙ p q r s t u
    ⬡∙→⬡∙∙ H = doubleCompPath≡compPath p q r ∙ H ∙ sym (doubleCompPath≡compPath u t s)

    --      b₁ ──q₁──→ c₂                 b₁ ──q₁──→ c₂
    --     ^             \               ^             \
    --    p₀              r₂            p₀              r₂
    --   /                 v           /                 v
    -- a₀        ∙∙         d₃   ↦   a₀        ∙          d₃
    --   \                 ^           \                 ^
    --    u₅              s₃            u₅              s₃
    --     v             /               v             /
    --      f₅ ──t₄──→ e₄                 f₅ ──t₄──→ e₄
    --
    ⬡∙∙→⬡∙ : Hexagon∙∙ p q r s t u → Hexagon∙ p q r s t u
    ⬡∙∙→⬡∙ H = sym (doubleCompPath≡compPath p q r) ∙ H ∙ doubleCompPath≡compPath u t s

    --      b₁ ──q₁──→ c₂
    --     ^             \
    --    p₀              r₂         c₂ ─────r₂──────→ d₃
    --   /                 v         ↑                 ↑
    -- a₀        ∙∙         d₃   ↦   p₀ (b₁) q₁  ₀₂₃₅  t₄ (e₄) s₃
    --   \                 ^         │                 │
    --    u₅              s₃         a₀ ─────u₅──────→ f₅
    --     v             /
    --      f₅ ──t₄──→ e₄
    --
    ⬡∙∙→⬡₀₂₃₅ : Hexagon∙∙ p q r s t u → Hexagon₀₂₃₅ p q r s t u
    ⬡∙∙→⬡₀₂₃₅ = □-slide (□worm (∙∙-fill₀₀₂₃ p q (sym r)) (λ i j → r (i ∨ ~ j))
      (∙∙-fill₀₁₃₃ u t (sym s)) (⬭refl₀₀₁₀ u))

    --      b₁ ──q₁──→ c₂
    --     ^             \
    --    p₀              r₂         b₁ ──q₁──(c₂)──r₂──→ d₃
    --   /                 v         ↑                    ↑
    -- a₀        ∙          d₃   ↦   p₀       ₀₁₃₄        s₃
    --   \                 ^         │                    │
    --    u₅              s₃         a₀ ──u₅──(f₅)──t₄──→ e₄
    --     v             /
    --      f₅ ──t₄──→ e₄
    --
    ⬡∙→⬡₀₁₃₄ : Hexagon∙ p q r s t u → Hexagon₀₁₃₄ p q r s t u
    ⬡∙→⬡₀₁₃₄ H = compPath→Square (sym (H ∙ assoc u t s))

    --                                    b₁ ──q₁──→ c₂
    --                                   ^             \
    -- b₁ ──q₁──(c₂)──r₂──→ d₃          p₀              r₂
    -- ↑                    ↑          /                 v
    -- p₀       ₀₁₃₄        s₃   ↦   a₀        ∙          d₃
    -- │                    │          \                 ^
    -- a₀ ──u₅──(f₅)──t₄──→ e₄          u₅              s₃
    --                                   v             /
    --                                    f₅ ──t₄──→ e₄
    --
    ⬡₀₁₃₄→⬡∙ : Hexagon₀₁₃₄ p q r s t u → Hexagon∙ p q r s t u
    ⬡₀₁₃₄→⬡∙ H = sym (Square→compPath H) ∙ sym (assoc u t s)

    --      b₁ ──q₁──→ c₂
    --     ^             \
    --    p₀              r₂         c₂ ─────r₂──────→ d₃
    --   /                 v         ↑                 ↑
    -- a₀        ∙          d₃   ↦   p₀ (b₁) q₁  ₀₂₃₅  t₄ (e₄) s₃
    --   \                 ^         │                 │
    --    u₅              s₃         a₀ ─────u₅──────→ f₅
    --     v             /
    --      f₅ ──t₄──→ e₄
    --
    ⬡∙→⬡₀₂₃₅ : Hexagon∙ p q r s t u → Hexagon₀₂₃₅ p q r s t u
    ⬡∙→⬡₀₂₃₅ H = compPath→Square (sym H ∙ assoc p q r)

    --                                         b₁ ──q₁──→ c₂
    --                                        ^             \
    -- c₂ ─────r₂──────→ d₃                  p₀              r₂
    -- ↑                 ↑                  /                 v
    -- p₀ (b₁) q₁  ₀₂₃₅  t₄ (e₄) s₃   ↦   a₀        ∙          d₃
    -- │                 │                  \                 ^
    -- a₀ ─────u₅──────→ f₅                  u₅              s₃
    --                                        v             /
    --                                         f₅ ──t₄──→ e₄
    --
    ⬡₀₂₃₅→⬡∙ : Hexagon₀₂₃₅ p q r s t u → Hexagon∙ p q r s t u
    ⬡₀₂₃₅→⬡∙ H = assoc p q r ∙ sym (Square→compPath H)

    --      b₁ ──q₁──→ c₂
    --     ^             \
    --    p₀              r₂         d₃ ────────s₃⁻¹─────────→ e₄
    --   /                 v         ↑                         ↑
    -- a₀        ∙          d₃   ↦   p₀ (b₁) q₁ (c₂) r₂  ₀₃₄₅  t₄
    --   \                 ^         │                         │
    --    u₅              s₃         a₀ ─────────u₅──────────→ f₅
    --     v             /
    --      f₅ ──t₄──→ e₄
    --
    ⬡∙→⬡₀₃₄₅ : Hexagon∙ p q r s t u → Hexagon₀₃₄₅ p q r s t u
    ⬡∙→⬡₀₃₄₅ H = compPath→Square (sym
      (ap (_∙ sym s) H ∙ sym (assoc u (t ∙ s) (sym s))
      ∙ ap (u ∙_) (sym (assoc t s (sym s)) ∙ ap (t ∙_) (rCancel s) ∙ sym (rUnit t))))

    -- b₁ ──q₁──(c₂)──r₂──→ d₃       b₁ ──────q₁───────→ c₂
    -- ↑                    ↑        ↑                   ↑
    -- p₀       ₀₁₃₄        s₃   ↦   u₅⁻¹ (a₀) p₀  ₅₁₂₄  s₃ (d₃) r₂⁻¹
    -- │                    │        │                   │
    -- a₀ ──u₅──(f₅)──t₄──→ e₄       f₅ ──────t₄───────→ e₄
    --
    ⬡₀₁₃₄→⬡₅₁₂₄ : Hexagon₀₁₃₄ p q r s t u → Hexagon₅₁₂₄ p q r s t u
    ⬡₀₁₃₄→⬡₅₁₂₄ = □-slide (□worm (∙-fill₀₁₂₂ (sym u) p) (λ i j → ∙-fill₀₀₂₁ q r i (~ j))
      (∙-fill₀₀₂₁ s (sym r)) (λ i j → ∙-fill₀₁₂₂ u t i (~ j)))

    -- e₄ ─────s₃──────→ d₃               b₁ ──────q₁───────→ c₂
    -- ↑                 ↑                ↑                   ↑
    -- u₅ (f₅) t₄  ₀₄₃₁  q₁ (c₂) r₂   ↦   u₅⁻¹ (a₀) p₀  ₅₁₂₄  s₃ (d₃) r₂⁻¹
    -- │                 │                │                   │
    -- a₀ ─────p₀──────→ b₁               f₅ ──────t₄───────→ e₄
    --
    ⬡₀₄₃₁→⬡₅₁₂₄ : Hexagon₀₄₃₁ p q r s t u → Hexagon₅₁₂₄ p q r s t u
    ⬡₀₄₃₁→⬡₅₁₂₄ H = ⬡₀₁₃₄→⬡₅₁₂₄ (flipSquare H)

    -- b₁ ──q₁──(c₂)──r₂──→ d₃       c₂ ──r₂──(d₃)──s₃⁻¹──→ e₄
    -- ↑                    ↑        ↑                      ↑
    -- p₀       ₀₁₃₄        s₃   ↦   q₁        ₁₂₄₅         t₄
    -- │                    │        │                      │
    -- a₀ ──u₅──(f₅)──t₄──→ e₄       b₁ ──p₀⁻¹──(a₀)──u₅──→ f₅
    --
    ⬡₀₁₃₄→⬡₁₂₄₅ : Hexagon₀₁₃₄ p q r s t u → Hexagon₁₂₄₅ p q r s t u
    ⬡₀₁₃₄→⬡₁₂₄₅ H = □-rot₁ (□-slide (□worm (λ i j → ∙-fill₀₀₂₁ (sym p) u (~ i) j)
      (λ i j → ∙-fill₀₀₂₁ q r i (~ j)) (λ i j → ∙-fill₀₁₂₂ r (sym s) (~ i) j)
      (λ i j → ∙-fill₀₁₂₂ u t i (~ j))) H)

    -- b₁ ──q₁──(c₂)──r₂──→ d₃       d₃ ────s₃⁻¹─────→ e₄
    -- ↑                    ↑        ↑                 ↑
    -- p₀       ₀₁₃₄        s₃   ↦   q₁ (c₂) r₂  ₁₃₄₀  u₅ (f₅) t₄
    -- │                    │        │                 │
    -- a₀ ──u₅──(f₅)──t₄──→ e₄       b₁ ────p₀⁻¹─────→ a₀
    --
    ⬡₀₁₃₄→⬡₁₃₄₀ : Hexagon₀₁₃₄ p q r s t u → Hexagon₁₃₄₀ p q r s t u
    ⬡₀₁₃₄→⬡₁₃₄₀ H = □-symᵢ (flipSquare H)

    --      b₁ ──q₁──→ c₂
    --     ^             \
    --    p₀              r₂         c₂ ──r₂──(d₃)──s₃⁻¹──→ e₄
    --   /                 v         ↑                      ↑
    -- a₀        ∙          d₃   ↦   q₁        ₁₂₄₅         t₄
    --   \                 ^         │                      │
    --    u₅              s₃         b₁ ──p₀⁻¹──(a₀)──u₅──→ f₅
    --     v             /
    --      f₅ ──t₄──→ e₄
    --
    ⬡∙→⬡₁₂₄₅ : Hexagon∙ p q r s t u → Hexagon₁₂₄₅ p q r s t u
    ⬡∙→⬡₁₂₄₅ = ⬡₀₁₃₄→⬡₁₂₄₅ ∘ ⬡∙→⬡₀₁₃₄

    --      b₁ ──q₁──→ c₂
    --     ^             \
    --    p₀              r₂         d₃ ────s₃⁻¹─────→ e₄
    --   /                 v         ↑                 ↑
    -- a₀        ∙          d₃   ↦   q₁ (c₂) r₂  ₁₃₄₀  u₅ (f₅) t₄
    --   \                 ^         │                 │
    --    u₅              s₃         b₁ ────p₀⁻¹─────→ a₀
    --     v             /
    --      f₅ ──t₄──→ e₄
    --
    ⬡∙→⬡₁₃₄₀ : Hexagon∙ p q r s t u → Hexagon₁₃₄₀ p q r s t u
    ⬡∙→⬡₁₃₄₀ = ⬡₀₁₃₄→⬡₁₃₄₀ ∘ ⬡∙→⬡₀₁₃₄

    --      b₁ ──q₁──→ c₂
    --     ^             \
    --    p₀              r₂         f₅ ──t₄──(e₄)──s₃──→ d₃
    --   /                 v         ↑                    ↑
    -- a₀         ∙         d₃   ↦   u₅       ₀₅₃₂        r₂
    --   \                 ^         │                    │
    --    u₅              s₃         a₀ ──p₀──(b₁)──q₁──→ c₂
    --     v             /
    --      f₅ ──t₄──→ e₄
    --
    ⬡∙→⬡₀₅₃₂ : Hexagon∙ p q r s t u → Hexagon₀₅₃₂ p q r s t u
    ⬡∙→⬡₀₅₃₂ = flipSquare ∘ ⬡∙→⬡₀₂₃₅

    --      b₁ ──q₁──→ c₂
    --     ^             \
    --    p₀              r₂         d₃ ─────r₂⁻¹──────→ c₂
    --   /                 v         ↑                   ↑
    -- a₀        ∙          d₃   ↦   u₅ ∙ t₄ ∙ s₃  ₀₃₂₁  q₁
    --   \                 ^         │                   │
    --    u₅              s₃         a₀ ──────p₀───────→ b₁
    --     v             /
    --      f₅ ──t₄──→ e₄
    --
    ⬡∙→⬡₀₃₂₁ : Hexagon∙ p q r s t u → Hexagon₀₃₂₁ p q r s t u
    ⬡∙→⬡₀₃₂₁ H = □∙→□ (ap (_∙ sym r) (sym H ∙ assoc p q r) ∙ compPathr-cancel (sym r) (p ∙ q))

module _ {a b c d e f : A}
  {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : e ≡ d} {t : f ≡ e} {u : a ≡ f} where
  opaque

    --      b₁ ──q₁──→ c₂                 a₁ ──p₀──→ b₂
    --     ^             \               ^             \
    --    p₀              r₂            u₅⁻¹            q₁
    --   /                 v           /                 v
    -- a₀        ∙          d₃   ↦   f₀        ∙          c₃
    --   \                 ^           \                 ^
    --    u₅              s₃            t₄              r₂⁻¹
    --     v             /               v             /
    --      f₅ ──t₄──→ e₄                 e₅ ──s₃──→ d₄
    --
    ⬡∙→⬡∙₅₀₁₂₃₄ : Hexagon∙ p q r s t u → Hexagon∙₅₀₁₂₃₄ p q r s t u
    ⬡∙→⬡∙₅₀₁₂₃₄ = ⬡₀₁₃₄→⬡∙ ∘ □-rot₃ ∘ ⬡∙→⬡₀₂₃₅

module _ {a b : A} {p q : a ≡ b} where

  ⬭→⬡∙∙₀₀₀₁₁₁ : Bigon p q → Bigon₀₀₀₁₁₁ p q
  ⬭→⬡∙∙₀₀₀₁₁₁ B i j =
    hcomp (λ k →
             λ { (i = i0) → doubleCompPath-filler refl refl p k j
               ; (i = i1) → doubleCompPath-filler q refl refl k j
               ; (j = i0) → q (i ∧ ~ k)
               ; (j = i1) → p (i ∨ k)  })
             (B (~ j) i)

module _ {a b : A} (p : a ≡ b) where

  ⬡refl₀₀₀₁₁₁ : Bigon₀₀₀₁₁₁ p p
  ⬡refl₀₀₀₁₁₁ = ⬭→⬡∙∙₀₀₀₁₁₁ (⬭refl₀₁₁₀ p)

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
