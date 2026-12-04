import AFTD.Prelude

/-!
# finite_positive_sum_with_anchor

Topic: graphs   Node: 4da36a32fe4d

Provenance: helper lemma. Positive dense-core pendant-arm splice toward OP-2435, arXiv:2611.34295.

If every term in a finite sum is at least a positive L, the type contains distinct r and w, and B is at least minus the r term, then the sum plus B is positive.
-/

open Finset

theorem finite_positive_sum_with_anchor {V : Type*} [Fintype V] [DecidableEq V]
    (r w : V) (hrw : w ≠ r) (C : V → ℚ) (B L : ℚ)
    (hL : 0 < L) (hC : ∀ v, L ≤ C v) (hB : -C r ≤ B) :
    0 < (∑ v : V, C v)+B := by
  have hn : ∀ v, 0 ≤ C v := fun v => le_trans (le_of_lt hL) (hC v)
  have hwmem : w ∈ Finset.univ.erase r := by simp [hrw]
  have hw : C w ≤ ∑ v ∈ Finset.univ.erase r, C v := by
    apply Finset.single_le_sum
    · intro v hv
      exact hn v
    · exact hwmem
  have hsum : C r + (∑ v ∈ Finset.univ.erase r, C v) = ∑ v : V, C v := by
    exact Finset.add_sum_erase _ _ (Finset.mem_univ r)
  have hwp := hC w
  linarith
