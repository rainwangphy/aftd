import AFTD.Prelude

/-!
# sum_sq_sub_pos_of_ne

Topic: equilibria   Node: ce1cafcfdf7a

Provenance: helper lemma. arXiv:2612.26748, proof of Theorem 1

For any finite type α and distinct real-valued functions f ≠ g on α, the sum of squared differences ∑ x : α, (f x - g x)^2 is strictly positive.
-/

open Finset in
/-- The sum of squared differences of two distinct real functions on a finite type is strictly positive. -/
lemma sum_sq_sub_pos_of_ne {α : Type*} [Fintype α] (f g : α → ℝ) (h : f ≠ g) :
    0 < ∑ x : α, (f x - g x) ^ 2 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  refine Finset.sum_pos' (fun y _ => sq_nonneg _) ⟨x, Finset.mem_univ x, ?_⟩
  exact sq_pos_of_ne_zero (sub_ne_zero_of_ne hx)
