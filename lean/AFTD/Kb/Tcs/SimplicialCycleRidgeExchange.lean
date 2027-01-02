import AFTD.Prelude
import AFTD.Kb.Tcs.SimplicialBoundary
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# simplicial_cycle_ridge_exchange

Topic: combinatorics   Node: d60b1cc5a5ca

Provenance: helper lemma. IN-3827. OP-4706, arXiv:2612.45590, Questions 7.1 and 7.2. The single-ridge cancellation step in the argument after Question 7.2.

For a finite vertex set with an injective numerical labeling and a field of coefficients, take any function on finite vertex sets with zero simplicial boundary. For each set C with nonzero coefficient and each vertex x in C, some y outside C replaces x to give another set with nonzero coefficient.
-/

open scoped Classical
open Finset

theorem simplicial_cycle_ridge_exchange {L : Type*} [Fintype L] {K : Type*} [Field K]
    (o : L ↪ ℕ) (c : Finset L → K)
    (hz : @simplicial_boundary L _ (Classical.typeDecidableEq L)
      (LinearOrder.lift' o o.injective) K _ c = 0)
    (C : Finset L) (hc : c C ≠ 0) (x : L) (hx : x ∈ C) :
    ∃ y, y ∉ C ∧ c (insert y (C.erase x)) ≠ 0 := by
  let : LinearOrder L := LinearOrder.lift' o o.injective
  let : DecidableEq L := Classical.typeDecidableEq L
  by_contra! bad
  let S := C.erase x
  have eq := congrFun hz S
  change (∑ v : L, if v ∉ S then (-1 : K) ^ (S.filter (· < v)).card *
    c (insert v S) else 0) = 0 at eq
  rw [sum_eq_single x] at eq
  · have nx : x ∉ S := notMem_erase _ _
    rw [if_pos nx, show insert x S = C from insert_erase hx] at eq
    exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc) eq
  · intro y _ yx
    by_cases hy : y ∈ C
    · exact if_neg (not_not.mpr (mem_erase.mpr ⟨yx,hy⟩))
    · rw [show c (insert y S) = 0 from bad y hy,mul_zero,ite_self]
  · exact fun hm => (hm (mem_univ _)).elim
