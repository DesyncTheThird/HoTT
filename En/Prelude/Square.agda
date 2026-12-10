module En.Prelude.Square where

open import En.Prelude.Slide public

private
  variable
    A : Type ℓ

compPath≡refl→≡sym : {a b : A} {p : a ≡ b} {q : b ≡ a}
  → Triangle∙ p q refl → Bigon p (sym q)
compPath≡refl→≡sym {p = p} {q} B =
  rUnit p ∙ ap (p ∙_) (sym (rCancel q)) ∙ assoc p q (sym q) ∙ ap (_∙ sym q) B ∙ sym (lUnit (sym q))


module _ {a b c d : A} {p : a ≡ b} {q : b ≡ c} {r : d ≡ c} {s : a ≡ d} where

  opaque

    □∙₀₃→□ : Square∙₀₃ p q r s → Square p r s q
    □∙₀₃→□ S = compPath→Square
      (ap (_∙ r) (sym S) ∙ sym (assoc p (q ∙ sym r) r)
      ∙ ap (p ∙_) (sym (assoc q (sym r) r) ∙ ap (q ∙_) (lCancel r) ∙ sym (rUnit q)))

    □∙₃₂→□ : Square∙₃₂ p q r s → Square p r s q
    □∙₃₂→□ S = compPath→Square
      (ap (s ∙_) (sym S) ∙ assoc s (sym s) (p ∙ q)
      ∙ ap (_∙ (p ∙ q)) (rCancel s) ∙ sym (lUnit (p ∙ q)))

    □→□₀₁₂₂ : Square p r s q → Square₀₁₂₂ p q r s
    □→□₀₁₂₂ = □-slide (□worm (⬭refl₀₀₁₁ p) (⬭refl₀₀₁₁ q) (⬭refl₀₁₁₁ r) (∙-fill₀₀₂₁ s r))

    □→□₁₁₂₃ : Square p r s q → Square₁₁₂₃ p q r s
    □→□₁₁₂₃ = □-slide (□worm (⬭refl₀₁₁₁ p) (⬭refl₀₀₁₁ q) (⬭refl₀₀₁₁ r) (∙-fill₀₁₂₂ (sym p) s))

    □→□₁₃₂₁ : Square p r s q → Square₁₃₂₁ p q r s
    □→□₁₃₂₁ S = □-slide (□worm (∙-fill₀₁₂₂ (sym p) s) (⬭refl₀₀₁₁ r) (⬭refl₀₀₁₁ q) (⬭refl₀₁₁₁ p)) (flipSquare S)

    □→□₀₁₃₃ : Square p r s q → Square₀₁₃₃ p q r s
    □→□₀₁₃₃ S = □-slide (□worm (⬭refl₀₀₁₁ p) (∙-fill₀₀₂₁ q (sym r)) (λ i j → r (i ∧ ~ j)) (⬭refl₀₀₁₁ s)) S

    □-symᵢ : Square p r s q → Square r p (sym s) (sym q)
    □-symᵢ S i j = S (~ i) j

    □-symⱼ : Square p r s q → Square (sym p) (sym r) q s
    □-symⱼ S i j = S i (~ j)

    □-rot₁ : Square p r s q → Square q s (sym p) (sym r)
    □-rot₁ S i j = S j (~ i)

    □-rot₃ : Square p r s q → Square (sym s) (sym q) r p
    □-rot₃ S i j = S (~ j) i


module _ where

  open □Wormhole

  □→□∙-worm : {a b c d : A} (p : a ≡ b) (q : b ≡ c) (r : d ≡ c) (s : a ≡ d)
    → □Wormhole p q r s refl (p ∙ q) refl (s ∙ r)
  □→□∙-worm {a = a} p q r s .e₀ _ = a
  □→□∙-worm p q r s .e₁ = sym p
  □→□∙-worm {c = c} p q r s .e₂ _ = c
  □→□∙-worm p q r s .e₃ = r
  □→□∙-worm p q r s .S₀ i j = p (i ∧ ~ j)
  □→□∙-worm p q r s .S₁ = ∙-fill₀₁₂₂ p q
  □→□∙-worm p q r s .S₂ = ⬭refl₀₁₁₁ r
  □→□∙-worm p q r s .S₃ = ∙-fill₀₀₂₁ s r


module _ {a b c d : A} {p : a ≡ b} {q : b ≡ c} {r : d ≡ c} {s : a ≡ d} where

  opaque

    □∙→□ : Square∙ p q r s → Square p r s q
    □∙→□ P = □-slide (□worm-sym (□→□∙-worm p q r s)) (λ i j → P (~ j) i)

    □→□∙ : Square p r s q → Square∙ p q r s
    □→□∙ S i j = □-slide (□→□∙-worm p q r s) S j (~ i)

    □→□∙₀₃ : Square p r s q → Square∙₀₃ p q r s
    □→□∙₀₃ S = assoc p q (sym r) ∙ ap (_∙ sym r) (□→□∙ S) ∙ compPathr-cancel (sym r) s

    □∙≃□ : Square∙ p q r s ≃ Square p r s q
    □∙≃□ = isoEquiv □∙→□ □→□∙ (sec , ret)
      where
        sec : section □∙→□ □→□∙
        sec = □-slide-sym (□→□∙-worm p q r s)
        ret : retract □∙→□ □→□∙
        ret P l i j = □-slide-sym (□worm-sym (□→□∙-worm p q r s)) (λ i j → P (~ j) i) l j (~ i)


module _ where

  private
    variable
      a b c d : A
      a' b' c' d' : A
      p : a ≡ b
      q : b ≡ c
      r : d ≡ c
      s : a ≡ d
      p' : a' ≡ b'
      q' : b' ≡ c'
      r' : d' ≡ c'
      s' : a' ≡ d'

  □∙→□-slide : (W : □Wormhole p q r s p' q' r' s') (S : Square∙ p q r s)
    → □∙→□ {p = p'} {q = q'} {r = r'} {s = s'} (□∙-slide W S)
    ≡ □-slide W (□∙→□ {p = p} {q = q} {r = r} {s = s} S)
  □∙→□-slide W S = sorry -- TODO: □∙→□ is natural in the wormhole (□∙→□-slide)

□-inv : {a b c : A} (p : a ≡ b) (q : c ≡ a) → Square p q (q ⁻¹) (p ⁻¹)
□-inv p q = compPath→Square (lCancel q ∙ sym (rCancel p))

□-refl : {a b c : A} (p : a ≡ b) (q : b ≡ c) → Square p q p q
□-refl p q = □∙→□ refl

□-ap : ∀ {ℓ'} {B : Type ℓ'} {a b c d : A} {p : a ≡ b} {q : b ≡ c} {r : d ≡ c} {s : a ≡ d}
  (f : A → B) → Square p r s q → Square (ap f p) (ap f r) (ap f s) (ap f q)
□-ap f S i j = f (S i j)

forceSquare : {a b c : A} {p : a ≡ b} {q : c ≡ a}
  → Square p q (q ⁻¹) (p ⁻¹) → Square refl q ((q ∙ p) ⁻¹) (p ⁻¹)
forceSquare {p = p} {q} _ = □-symᵢ (compPath→Square (sym (rUnit (q ∙ p))))

module _ {a b c d : A} {p : a ≡ b} {q q' : b ≡ c} {r : d ≡ c} {s : a ≡ d} where

  □-uniq₁ : Square p r s q → Square p r s q' → q ≡ q'
  □-uniq₁ S S' =
    sym (compPathl-cancel (sym p) q) ∙ ap (sym p ∙_) (□→□∙ S ∙ sym (□→□∙ S')) ∙ compPathl-cancel (sym p) q'
