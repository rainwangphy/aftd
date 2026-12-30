import AFTD.Prelude

/-!
# kneser_shift_intersecting

Topic: combinatorics   Node: 83425f5c3023

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum. Opposite shifts for two intersecting families, arXiv:2612.43430, and the prefix-count order.

Compression along a single pair preserves the property that any two members of the family intersect.
-/

open Finset in
theorem kneser_shift_intersecting {α : Type*} [DecidableEq α] {i j : α}
    {R : Finset (Finset α)}
    (hR : Set.Intersecting (↑R : Set (Finset α))) :
    Set.Intersecting (↑(UV.compression {i} {j} R) : Set (Finset α)) := by
  intro A hA B hB hd
  obtain ⟨U, V, hU, hV, hUV, hu⟩ :
      ∃ U V : Finset α, U ∈ UV.compression {i} {j} R ∧
        V ∈ UV.compression {i} {j} R ∧ Disjoint U V ∧ U ∉ R := by
    by_cases ha : A ∈ R
    · by_cases hb : B ∈ R
      · exact (hR ha hb hd).elim
      · exact ⟨B, A, hB, hA, hd.symm, hb⟩
    · exact ⟨A, B, hA, hB, hd, ha⟩
  have hpre := UV.sup_sdiff_mem_of_mem_compression_of_notMem hU hu
  have hi : Disjoint ({i} : Finset α) V :=
    hUV.mono_left (UV.le_of_mem_compression_of_notMem hU hu)
  by_cases hj : j ∈ V
  · have hpre' := UV.sup_sdiff_mem_of_mem_compression hV
      (singleton_subset_iff.mpr hj) hi
    refine hR hpre hpre' (Finset.disjoint_left.mpr ?_)
    intro z hz hz'
    rw [sup_eq_union, mem_sdiff, mem_union] at hz hz'
    exact Finset.disjoint_left.mp hUV (hz.1.resolve_right hz'.2) (hz'.1.resolve_right hz.2)
  · have hv : V ∈ R := by
      by_contra hn
      have iv : ({i} : Finset α) ⊆ V := UV.le_of_mem_compression_of_notMem hV hn
      exact Finset.disjoint_singleton_left.mp hi (singleton_subset_iff.mp iv)
    refine hR hpre hv (Finset.disjoint_left.mpr ?_)
    intro z hz hz'
    rw [sup_eq_union, mem_sdiff, mem_union] at hz
    exact Finset.disjoint_left.mp hUV
      (hz.1.resolve_right (Finset.disjoint_right.mp (Finset.disjoint_singleton_left.mpr hj) hz')) hz'
