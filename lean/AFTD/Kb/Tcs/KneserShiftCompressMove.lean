import AFTD.Prelude

/-!
# kneser_shift_compress_move

Topic: combinatorics   Node: 40717d4b1b9a

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum. Opposite shifts for two intersecting families, arXiv:2612.43430, and the prefix-count order.

If the inserted point is absent and the removed point is present, a singleton compression equals deletion followed by insertion.
-/

open Finset in
theorem kneser_shift_compress_move {S : Finset ℕ} {i j : ℕ} (hi : i ∉ S) (hj : j ∈ S) :
    UV.compress {i} {j} S = insert i (S.erase j) := by
  have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
  have hd : Disjoint ({i} : Finset ℕ) S := disjoint_singleton_left.mpr hi
  have hl : ({j} : Finset ℕ) ≤ S := singleton_subset_iff.mpr hj
  rw [UV.compress_of_disjoint_of_le hd hl, Finset.sup_eq_union, Finset.union_singleton,
    sdiff_singleton_eq_erase, erase_insert_of_ne hne]
