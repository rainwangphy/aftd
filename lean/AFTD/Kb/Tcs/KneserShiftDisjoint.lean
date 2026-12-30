import AFTD.Prelude

/-!
# kneser_shift_disjoint

Topic: combinatorics   Node: 7ee3170ce31f

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum. Opposite shifts for two intersecting families, arXiv:2612.43430, and the prefix-count order.

Compressing two disjoint families in opposite directions along one pair preserves their disjointness as families.
-/

open Finset in
theorem kneser_shift_disjoint {α : Type*} [DecidableEq α] {i j : α}
    {R S : Finset (Finset α)} (h : Disjoint R S) :
    Disjoint (UV.compression {i} {j} R) (UV.compression {j} {i} S) := by
  refine Finset.disjoint_left.mpr ?_
  intro A ha hb
  by_cases hr : A ∈ R
  · by_cases hs : A ∈ S
    · exact Finset.disjoint_left.mp h hr hs
    · have sub := UV.le_of_mem_compression_of_notMem hb hs
      have sep := UV.disjoint_of_mem_compression_of_notMem hb hs
      exact Finset.disjoint_left.mp h (UV.sup_sdiff_mem_of_mem_compression ha sub sep)
        (UV.sup_sdiff_mem_of_mem_compression_of_notMem hb hs)
  · have sub := UV.le_of_mem_compression_of_notMem ha hr
    have sep := UV.disjoint_of_mem_compression_of_notMem ha hr
    exact Finset.disjoint_left.mp h (UV.sup_sdiff_mem_of_mem_compression_of_notMem ha hr)
      (UV.sup_sdiff_mem_of_mem_compression hb sub sep)
