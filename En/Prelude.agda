module En.Prelude where

open import En.Prelude.Base public
open import En.Prelude.Except public
open import En.Prelude.Ap public
open import En.Prelude.Pasting public
open import En.Prelude.Dec public
open import En.Prelude.Eta public

isGroupoid→isPropSquare : ∀ {ℓ} {C : Type ℓ} → isGroupoid C
  → {a b c d : C} {p : a ≡ b} {q : c ≡ d} {r : a ≡ c} {s : b ≡ d} → isProp (Square p q r s)
isGroupoid→isPropSquare isGroupoidC = isOfHLevelPathP' 1 (isGroupoidC _ _) _ _

isSet→Square :
  ∀ {ℓ}
  {A : Type ℓ}
  (isSet : isSet A)
  (a₀₀ : A) (a₀₁ : A) (a₀₋ : PathP (λ j → A) a₀₀ a₀₁)
  (a₁₀ : A) (a₁₁ : A) (a₁₋ : PathP (λ j → A) a₁₀ a₁₁)
  (a₋₀ : PathP (λ i → A) a₀₀ a₁₀) (a₋₁ : PathP (λ i → A) a₀₁ a₁₁)
  → Square a₀₋ a₁₋ a₋₀ a₋₁
isSet→Square isset _ _ a₀₋ _ _ a₁₋ a₋₀ a₋₁ =
  compPath→Square (isset (a₋₀ i0) (a₋₁ i1) ((λ i → a₋₀ i) ∙ a₁₋) (a₀₋ ∙ (λ i → a₋₁ i)))

isGroupoid→Cube :
  ∀ {ℓ}
  {B : Type ℓ}
  {c₀₀₀ : B} {c₀₀₁ : B} {c₀₁₀ : B} {c₀₁₁ : B}
  {c₁₀₀ : B} {c₁₀₁ : B} {c₁₁₀ : B} {c₁₁₁ : B}
  {c₀₀₋ : Path B c₀₀₀ c₀₀₁} {c₀₁₋ : Path B c₀₁₀ c₀₁₁}
  {c₀₋₀ : Path B c₀₀₀ c₀₁₀} {c₀₋₁ : Path B c₀₀₁ c₀₁₁}
  {c₁₀₋ : Path B c₁₀₀ c₁₀₁} {c₁₁₋ : Path B c₁₁₀ c₁₁₁}
  {c₁₋₀ : Path B c₁₀₀ c₁₁₀} {c₁₋₁ : Path B c₁₀₁ c₁₁₁}
  {c₋₀₀ : Path B c₀₀₀ c₁₀₀} {c₋₀₁ : Path B c₀₀₁ c₁₀₁}
  {c₋₁₀ : Path B c₀₁₀ c₁₁₀} {c₋₁₁ : Path B c₀₁₁ c₁₁₁}
  (c₀₋₋ : Square c₀₀₋ c₀₁₋ c₀₋₀ c₀₋₁)
  (c₁₋₋ : Square c₁₀₋ c₁₁₋ c₁₋₀ c₁₋₁)
  (c₋₀₋ : Square c₀₀₋ c₁₀₋ c₋₀₀ c₋₀₁)
  (c₋₁₋ : Square c₀₁₋ c₁₁₋ c₋₁₀ c₋₁₁)
  (c₋₋₀ : Square c₀₋₀ c₁₋₀ c₋₀₀ c₋₁₀)
  (c₋₋₁ : Square c₀₋₁ c₁₋₁ c₋₀₁ c₋₁₁)
  → isGroupoid B → Cube c₀₋₋ c₁₋₋ c₋₀₋ c₋₁₋ c₋₋₀ c₋₋₁
isGroupoid→Cube {B = B} = isGroupoid→CubeP (λ _ _ _ → B)


  -- CubeP : Type ℓ
  -- CubeP = PathP (λ i → SquareP (λ j k → B i j k)
  --                     (c₋₀₋ i) (c₋₁₋ i)
  --                     (c₋₋₀ i) (c₋₋₁ i))
  --                c₀₋₋ c₁₋₋

  -- isGroupoid→CubeP : isGroupoid (B i1 i1 i1) → CubeP
  -- isGroupoid→CubeP grpd =
  --   isOfHLevelPathP' 0 (isOfHLevelPathP' 1 (isOfHLevelPathP' 2 grpd _ _) _ _) _ _ .fst


doubleCompPath-square :
  ∀ {ℓ}
  {A : Type ℓ}
  {x y z w : A}
  (p : x ≡ y) (q : y ≡ z) (r : z ≡ w)
  → Square q (p ∙∙ q ∙∙ r) (sym p) r
doubleCompPath-square p q r j i =
  hfill (doubleComp-faces p r i) (inS (q i)) j

doubleCompPathP :
  ∀ {ℓ ℓ'}
  {A : Type ℓ} {B : A → Type ℓ'}
  {x y z w : A}
  {x* : B x} {y* : B y} {z* : B z} {w* : B w}
  {p : x ≡ y} {q : y ≡ z} {r : z ≡ w}
  (p* : PathP (λ i → B (p i)) x* y*) (q* : PathP (λ i → B (q i)) y* z*) (r* : PathP (λ i → B (r i)) z* w*)
  → PathP (λ i → B ((p ∙∙ q ∙∙ r) i)) x* w*
doubleCompPathP {B = B} {x* = x*} {p = p} {q = q} {r = r} p* q* r* i =
  comp (λ j → B (doubleCompPath-square p q r j i))
       (λ j → λ { (i = i0) → p* (~ j)
                ; (i = i1) → r* j })
       (q* i)

iterCompPath-square :
  ∀ {ℓ}
  {A : Type ℓ}
  {x y z w : A}
  (p : x ≡ y) (q : y ≡ z) (r : z ≡ w)
  → Square q (p ∙ q ∙ r) (sym p) r
iterCompPath-square p q r =
  compPath→Square (ap (sym p ∙_) (assoc p q r)
                  ∙ assoc (sym p) (p ∙ q) r
                  ∙ ap (_∙ r) (assoc (sym p) p q)
                  ∙ ap (_∙ r) (ap (_∙ q) (lCancel p)
                  ∙ sym (lUnit q)))

iterCompPathP :
  ∀ {ℓ ℓ'}
  {A : Type ℓ} {B : A → Type ℓ'}
  {x y z w : A}
  {x* : B x} {y* : B y} {z* : B z} {w* : B w}
  {p : x ≡ y} {q : y ≡ z} {r : z ≡ w}
  (p* : PathP (λ i → B (p i)) x* y*) (q* : PathP (λ i → B (q i)) y* z*) (r* : PathP (λ i → B (r i)) z* w*)
  → PathP (λ i → B ((p ∙ q ∙ r) i)) x* w*
iterCompPathP {B = B} {x* = x*} {p = p} {q = q} {r = r} p* q* r* i =
  comp (λ j → B (iterCompPath-square p q r j i))
       (λ j → λ { (i = i0) → p* (~ j)
                ; (i = i1) → r* j })
       (q* i)

private
  variable
    A B C D E F G H : Type ℓ

triple-⊗-leftHom : {_⊗A_ : A → A → A} {_⊗B_ : B → B → B} {h : A → B} {X Y Z : A} {X' Y' Z' : B}
  {p : h X ≡ X'}
  {q : h Y ≡ Y'}
  {r : h Z ≡ Z'}
  (f : ∀ x y → h (x ⊗A y) ≡ h x ⊗B h y)
  → Square (ap₂ _⊗B_ (f X Y) r) (ap₃ (λ x y z → (x ⊗B y) ⊗B z) p q r) (ap₂ _⊗B_ (f X Y) refl) (ap₂ _⊗B_ (ap₂ _⊗B_ p q) refl)
triple-⊗-leftHom {_⊗B_ = _⊗B_} {X = X} {Y} {p = p} {q} {r} f i j = □-refl (f X Y) (ap₂ _⊗B_ p q) i j ⊗B r j

triple-⊗-rightHom : (_⊗A_ : A → A → A) (_⊗B_ : B → B → B) {h : A → B} {X Y Z : A} {X' Y' Z' : B}
  {p : h X ≡ X'}
  {q : h Y ≡ Y'}
  {r : h Z ≡ Z'}
  (f : ∀ x y → h (x ⊗A y) ≡ h x ⊗B h y)
  → Square (ap₂ _⊗B_ p (f Y Z)) (ap₃ (λ x y z → x ⊗B (y ⊗B z)) p q r) (ap₂ _⊗B_ refl (f Y Z)) (ap₂ _⊗B_ refl (ap₂ _⊗B_ q r))
triple-⊗-rightHom _⊗A_ _⊗B_ {Y = Y} {Z} {p = p} {q} {r} f i j = (p j) ⊗B □-refl (f Y Z) (ap₂ _⊗B_ q r) i j
