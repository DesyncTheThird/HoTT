module En.Prelude.Bigon where

open import En.Prelude.Base public

private
  variable
    A : Type ℓ

--    --p-->
-- a₀        b₁
--    --q-->
--
-- b₁ =========> b₁     a₀ ----p----> b₁     b₁ =========> b₁     a₀ ----p----> b₁
-- ^             ^      ||            ||     ^             ||     ||            ^
-- p   ₀₁₁₀      q      ||  ₀₀₁₁      ||     p   ₀₁₁₁      ||     ||  ₀₀₁₀      q
-- |             |      ||            ||     |             ||     ||            |
-- a₀ =========> a₀     a₀ ----q----> b₁     a₀ ----q----> b₁     a₀ =========> a₀
--
Bigon Bigon₀₁₁₀ Bigon₀₀₁₁ Bigon₀₁₁₁ Bigon₀₀₁₀ : {a b : A} (p q : a ≡ b) → Type _
Bigon p q = p ≡ q                     -- (1,1) cell
Bigon₀₁₁₀ p q = Square p q refl refl  -- 1 0 | 0 1
Bigon₀₀₁₁ p q = Square refl refl q p  -- 0 1 | 1 0
Bigon₀₁₁₁ p q = Square p refl q refl  -- 1 0 | 1 0
Bigon₀₀₁₀ p q = Square refl q refl p  -- 0 1 | 0 1

module _ {a b : A} {p q : a ≡ b} where

  ⬭→⬭₀₁₁₀ : Bigon p q → Bigon₀₁₁₀ p q
  ⬭→⬭₀₁₁₀ B = B

  ⬭₀₁₁₀→⬭ : Bigon₀₁₁₀ p q → Bigon p q
  ⬭₀₁₁₀→⬭ B = B

  ⬭→⬭₀₀₁₁ : Bigon p q → Bigon₀₀₁₁ p q
  ⬭→⬭₀₀₁₁ B i j = B (~ j) i

  ⬭₀₀₁₁→⬭ : Bigon₀₀₁₁ p q → Bigon p q
  ⬭₀₀₁₁→⬭ B j i = B i (~ j)

  ⬭₀₁₁₀→⬭₀₁₁₁ : Bigon₀₁₁₀ p q → Bigon₀₁₁₁ p q
  ⬭₀₁₁₀→⬭₀₁₁₁ B i j =
    hcomp (λ k →
            λ { (i = i0) → p j
              ; (i = i1) → q (j ∨ k)
              ; (j = i0) → q (i ∧ k)
              ; (j = i1) → b })
            (B i j)

  ⬭₀₁₁₁→⬭₀₁₁₀ : Bigon₀₁₁₁ p q → Bigon₀₁₁₀ p q
  ⬭₀₁₁₁→⬭₀₁₁₀ B i j =
    hcomp (λ k →
            λ { (i = i0) → p j
              ; (i = i1) → q (j ∨ ~ k)
              ; (j = i0) → q (i ∧ ~ k)
              ; (j = i1) → b })
            (B i j)

  ⬭₀₀₁₁→⬭₀₀₁₀ : Bigon₀₀₁₁ p q → Bigon₀₀₁₀ p q
  ⬭₀₀₁₁→⬭₀₀₁₀ B i j =
    hcomp (λ k →
            λ { (i = i0) → a
              ; (i = i1) → q (j ∨ ~ k)
              ; (j = i0) → q (i ∧ ~ k)
              ; (j = i1) → p i })
            (B i j)

  ⬭₀₀₁₀→⬭₀₀₁₁ : Bigon₀₀₁₀ p q → Bigon₀₀₁₁ p q
  ⬭₀₀₁₀→⬭₀₀₁₁ B i j =
    hcomp (λ k →
            λ { (i = i0) → a
              ; (i = i1) → q (j ∨ k)
              ; (j = i0) → q (i ∧ k)
              ; (j = i1) → p i })
            (B i j)

  ⬭→⬭₀₁₁₁ : Bigon p q → Bigon₀₁₁₁ p q
  ⬭→⬭₀₁₁₁ = ⬭₀₁₁₀→⬭₀₁₁₁ ∘ ⬭→⬭₀₁₁₀

  ⬭₀₁₁₁→⬭ : Bigon₀₁₁₁ p q → Bigon p q
  ⬭₀₁₁₁→⬭ = ⬭₀₁₁₀→⬭ ∘ ⬭₀₁₁₁→⬭₀₁₁₀

  ⬭→⬭₀₀₁₀ : Bigon p q → Bigon₀₀₁₀ p q
  ⬭→⬭₀₀₁₀ = ⬭₀₀₁₁→⬭₀₀₁₀ ∘ ⬭→⬭₀₀₁₁

  ⬭₀₀₁₀→⬭ : Bigon₀₀₁₀ p q → Bigon p q
  ⬭₀₀₁₀→⬭ = ⬭₀₀₁₁→⬭ ∘ ⬭₀₀₁₀→⬭₀₀₁₁

  --    --p-->               --q-->
  -- a₀        b₁    -->   a₀        b₁
  --    --q-->               --p-->
  --
  ⬭-flip : Bigon p q → Bigon q p
  ⬭-flip B = sym B

  --    --p-->               --sym q-->
  -- a₀        b₁    -->   b₁            a₀
  --    --q-->               --sym p-->
  --
  ⬭-rot : Bigon p q → Bigon (sym q) (sym p)
  ⬭-rot B = ap sym (sym B)

  --    --p'->
  --    --p-->
  -- a₀        b₁
  --    --q-->
  --
  _⬭∙₀⬭_ : {p' : a ≡ b} → Bigon p q → p ≡ p' → Bigon p' q
  B ⬭∙₀⬭ B' = sym B' ∙ B

  --    --p-->
  -- a₀        b₁
  --    --q-->
  --    --q'->
  --
  _⬭∙₁⬭_ : {q' : a ≡ b} → Bigon p q → q ≡ q' → Bigon p q'
  B ⬭∙₁⬭ B' = B ∙ B'

module _ {a b : A} where

  ⬭refl₀₁₁₀ : (p : a ≡ b) → Bigon₀₁₁₀ p p
  ⬭refl₀₁₁₀ p = refl

  ⬭refl₀₀₁₁ : (p : a ≡ b) → Bigon₀₀₁₁ p p
  ⬭refl₀₀₁₁ p i j = p i

  ⬭refl₀₁₁₁ : (p : a ≡ b) → Bigon₀₁₁₁ p p
  ⬭refl₀₁₁₁ p i j = p (i ∨ j)

  ⬭refl₀₀₁₀ : (p : a ≡ b) → Bigon₀₀₁₀ p p
  ⬭refl₀₀₁₀ p i j = p (i ∧ j)

  ⬭→⬭₀₁₁₀-refl : (p : a ≡ b) → ⬭→⬭₀₁₁₀ (refl {x = p}) ≡ ⬭refl₀₁₁₀ p
  ⬭→⬭₀₁₁₀-refl p = refl

  ⬭→⬭₀₀₁₁-refl : (p : a ≡ b) → ⬭→⬭₀₀₁₁ (refl {x = p}) ≡ ⬭refl₀₀₁₁ p
  ⬭→⬭₀₀₁₁-refl p = refl

  ⬭→⬭₀₁₁₁-refl : (p : a ≡ b) → ⬭→⬭₀₁₁₁ (refl {x = p}) ≡ ⬭refl₀₁₁₁ p
  ⬭→⬭₀₁₁₁-refl p = sorry -- TODO: ⬭→⬭₀₁₁₁ refl is ⬭refl₀₁₁₁

  ⬭→⬭₀₀₁₀-refl : (p : a ≡ b) → ⬭→⬭₀₀₁₀ (refl {x = p}) ≡ ⬭refl₀₀₁₀ p
  ⬭→⬭₀₀₁₀-refl p = sorry -- TODO: ⬭→⬭₀₀₁₀-refl is ⬭refl₀₀₁₀

module _ {a b : A} {p q : a ≡ b} where

  ⬭₀₁₁₀≃⬭ : Bigon₀₁₁₀ p q ≃ Bigon p q
  ⬭₀₁₁₀≃⬭ = isoEquiv ⬭₀₁₁₀→⬭ ⬭→⬭₀₁₁₀ ((λ _ → refl) , (λ _ → refl))

  ⬭₀₀₁₁≃⬭ : Bigon₀₀₁₁ p q ≃ Bigon p q
  ⬭₀₀₁₁≃⬭ = isoEquiv ⬭₀₀₁₁→⬭ ⬭→⬭₀₀₁₁ ((λ _ → refl) , (λ _ → refl))

  ⬭₀₁₁₁≃⬭₀₁₁₀ : Bigon₀₁₁₁ p q ≃ Bigon₀₁₁₀ p q
  ⬭₀₁₁₁≃⬭₀₁₁₀ = isoEquiv ⬭₀₁₁₁→⬭₀₁₁₀ ⬭₀₁₁₀→⬭₀₁₁₁ sorry -- TODO: ⬭₀₁₁₁ view inverse laws

  ⬭₀₀₁₀≃⬭₀₀₁₁ : Bigon₀₀₁₀ p q ≃ Bigon₀₀₁₁ p q
  ⬭₀₀₁₀≃⬭₀₀₁₁ = isoEquiv ⬭₀₀₁₀→⬭₀₀₁₁ ⬭₀₀₁₁→⬭₀₀₁₀ sorry -- TODO: ⬭₀₀₁₀ view inverse laws
