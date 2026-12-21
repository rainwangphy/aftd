import AFTD.Prelude

/-!
# schur_phase_tensor_sum_factor

Topic: quantum   Node: c55e4f5c8d89

Provenance: helper lemma. Helper for OP-4043 on unique finite phase decompositions under tensor powers. Compare arXiv:2003.14405, Section 5.

Summing a product of two-coordinate complex functions over two independent words factors into a product of double sums.
-/

theorem schur_phase_tensor_sum_factor {I N : Type} [Fintype I] [DecidableEq I] [Fintype N]
    (F : I → N → N → ℂ) :
    (∑ x : I → N, ∑ y : I → N, ∏ i, F i (x i) (y i)) =
      ∏ i, ∑ s : N, ∑ t : N, F i s t := by
  rw [Fintype.prod_sum (fun i s => ∑ t, F i s t)]
  exact Finset.sum_congr rfl fun x _ => (Fintype.prod_sum (fun i t => F i (x i) t)).symm
