import AFTD.Prelude

/-!
# kneser_overlap_cut_compress

Topic: combinatorics   Node: 9c3a2f92b310

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

For two finite families L and M of finite sets of natural numbers, if every member of L meets every member of M, compressing both from j toward i preserves that property.
-/

open Finset in
theorem kneser_overlap_cut_compress {i j : ℕ} (L M : Finset (Finset ℕ))
    (cross : ∀ A ∈ L, ∀ B ∈ M, ¬Disjoint A B) :
    ∀ A ∈ UV.compression {i} {j} L, ∀ B ∈ UV.compression {i} {j} M, ¬Disjoint A B := by
  have move (P Q : Finset (Finset ℕ))
      (c : ∀ X ∈ P, ∀ Y ∈ Q, ¬Disjoint X Y)
      (U : Finset ℕ) (hU : U ∈ UV.compression {i} {j} P)
      (V : Finset ℕ) (hV : V ∈ UV.compression {i} {j} Q)
      (hu : U ∉ P) (hUV : Disjoint U V) : False := by
    have hpre := UV.sup_sdiff_mem_of_mem_compression_of_notMem hU hu
    have hi : Disjoint ({i} : Finset ℕ) V :=
      hUV.mono_left (UV.le_of_mem_compression_of_notMem hU hu)
    by_cases hj : j ∈ V
    · have hpre' := UV.sup_sdiff_mem_of_mem_compression hV
        (singleton_subset_iff.mpr hj) hi
      refine c _ hpre _ hpre' (Finset.disjoint_left.mpr ?_)
      intro z hz hz'
      rw [sup_eq_union, mem_sdiff, mem_union] at hz hz'
      exact Finset.disjoint_left.mp hUV (hz.1.resolve_right hz'.2) (hz'.1.resolve_right hz.2)
    · have hv : V ∈ Q := by
        by_contra hn
        have iv : ({i} : Finset ℕ) ⊆ V := UV.le_of_mem_compression_of_notMem hV hn
        exact Finset.disjoint_singleton_left.mp hi (singleton_subset_iff.mp iv)
      refine c _ hpre V hv (Finset.disjoint_left.mpr ?_)
      intro z hz hz'
      rw [sup_eq_union, mem_sdiff, mem_union] at hz
      exact Finset.disjoint_left.mp hUV
        (hz.1.resolve_right (Finset.disjoint_right.mp (Finset.disjoint_singleton_left.mpr hj) hz')) hz'
  intro A ha B hb h
  by_cases a : A ∈ L
  · by_cases b : B ∈ M
    · exact cross A a B b h
    · exact move M L (fun Y y X x d => cross X x Y y d.symm) B hb A ha b h.symm
  · exact move L M cross A ha B hb a h
