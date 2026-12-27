import AFTD.Prelude

/-!
# exists_three_image_switch_equiv

Topic: graphs   Node: 9d512d9239d0

Provenance: helper lemma. arXiv:2612.40011, Section 2 (Step 3 of Lemma 3)

Let A and B be types, f : A ≃ B an equivalence, and x, x1, x2 ∈ A three pairwise distinct elements. Then there exists an equivalence f' : A ≃ B such that f'(x) = f(x1), f'(x1) = f(x2), f'(x2) = f(x), and f'(a) = f(a) for all a distinct from x, x1, and x2.
-/

open scoped Classical in
/-- Given an equivalence f : A ≃ B and three distinct vertices, there exists an equivalence cyclically permuting their images. -/
theorem exists_three_image_switch_equiv {A B : Type*} (f : A ≃ B)
    (x x1 x2 : A) (hx_x1 : x ≠ x1) (hx_x2 : x ≠ x2) (hx1_x2 : x1 ≠ x2) :
    ∃ f' : A ≃ B,
      f' x = f x1 ∧
      f' x1 = f x2 ∧
      f' x2 = f x ∧
      ∀ a : A, a ≠ x → a ≠ x1 → a ≠ x2 → f' a = f a := by
  let σ : Equiv.Perm A := (Equiv.swap x x1).trans (Equiv.swap x x2)
  let f' : A ≃ B := σ.trans f
  use f'
  refine ⟨?_, ?_, ?_, ?_⟩
  · show f (Equiv.swap x x2 (Equiv.swap x x1 x)) = f x1
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hx_x1.symm hx1_x2]
  · show f (Equiv.swap x x2 (Equiv.swap x x1 x1)) = f x2
    rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
  · show f (Equiv.swap x x2 (Equiv.swap x x1 x2)) = f x
    rw [Equiv.swap_apply_of_ne_of_ne hx_x2.symm hx1_x2.symm, Equiv.swap_apply_right]
  · intro a ha h1 h2
    show f (Equiv.swap x x2 (Equiv.swap x x1 a)) = f a
    rw [Equiv.swap_apply_of_ne_of_ne ha h1, Equiv.swap_apply_of_ne_of_ne ha h2]
