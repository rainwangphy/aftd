import AFTD.Prelude

/-!
# kneser_shift_uniform

Topic: combinatorics   Node: a568e0675cda

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum. Opposite shifts for two intersecting families, arXiv:2612.43430, and the prefix-count order.

Compressing a family of k-sets of the first N positions toward a point in this range preserves both the ground set condition and uniformity.
-/

open Finset in
theorem kneser_shift_uniform {i j N k : ℕ} {R : Finset (Finset ℕ)}
    (hi : i < N) (hR : ∀ X ∈ R, X ⊆ range N ∧ X.card = k) :
    ∀ X ∈ UV.compression {i} {j} R, X ⊆ range N ∧ X.card = k := by
  intro X hX
  rcases UV.mem_compression.mp hX with h | ⟨_, A, hA, rfl⟩
  · exact hR _ h.1
  obtain ⟨hsub, hc⟩ := hR A hA
  refine ⟨?_, by rw [UV.card_compress (u := {i}) (v := {j}) (by simp), hc]⟩
  rw [UV.compress]
  split
  · rw [sup_eq_union]
    exact sdiff_subset.trans (union_subset hsub (singleton_subset_iff.mpr (mem_range.mpr hi)))
  · exact hsub
