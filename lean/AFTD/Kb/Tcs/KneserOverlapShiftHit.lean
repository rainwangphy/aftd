import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapEarlySplit

/-!
# kneser_overlap_shift_hit

Topic: combinatorics   Node: c1547c9a8197

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Walk reduction for the case of one completely covered point. Tested the class bound in experiment 94490.

For an intersecting family R of subsets of [0,N) closed under shifts which weakly increase all prefix counts at fixed rank, every U,V in R have a prefix of length t≤N where their two counts sum to more than t.
-/

open Finset in
theorem kneser_overlap_shift_hit {N : ℕ} (R : Finset (Finset ℕ))
    (sub : ∀ U ∈ R, U ⊆ range N)
    (inter : ∀ U ∈ R, ∀ V ∈ R, ¬Disjoint U V)
    (shift : ∀ U ∈ R, ∀ T ⊆ range N, T.card = U.card →
      (∀ j ≤ N, (U ∩ range j).card ≤ (T ∩ range j).card) → T ∈ R) :
    ∀ U ∈ R, ∀ V ∈ R, ∃ t ≤ N, t < (U ∩ range t).card + (V ∩ range t).card := by
  intro U hu V hv
  by_contra! fail
  have lower (t : ℕ) (ht : t ≤ N) : (U ∩ range t).card ≤ (range t \ V).card := by
    have cut := fail t ht
    have e : (range t \ V) = range t \ (V ∩ range t) := by
      ext j
      simp only [mem_sdiff,mem_inter]
      tauto
    rw [e,card_sdiff_of_subset inter_subset_right,card_range]
    omega
  have sz := lower N le_rfl
  rw [inter_eq_left.mpr (sub U hu)] at sz
  obtain ⟨T,W,eq,card,ord⟩ := kneser_overlap_early_split _ _ sz
  have inc : T ⊆ range N \ V := Subset.trans subset_union_left eq.subset
  have mem : T ∈ R := by
    refine shift U hu T (Subset.trans inc sdiff_subset) card ?_
    intro t ht
    by_cases all : T ⊆ range t
    · rw [inter_eq_left.mpr all,card]
      exact card_le_card inter_subset_left
    obtain ⟨u,hut,large⟩ := not_subset.mp all
    have ge := Nat.le_of_not_gt (fun h => large (mem_range.mpr h))
    refine (lower t ht).trans (card_le_card ?_)
    intro j hj
    obtain ⟨small,no⟩ := mem_sdiff.mp hj
    have e : j ∈ T ∪ W := by
      rw [eq]
      exact mem_sdiff.mpr ⟨range_mono ht small,no⟩
    have t' := (mem_union.mp e).resolve_right
      (fun jw => (Nat.not_lt_of_le ge) ((ord u hut j jw).trans (mem_range.mp small)))
    exact mem_inter.mpr ⟨t',small⟩
  exact inter T mem V hv (disjoint_left.mpr fun j hj => (mem_sdiff.mp (inc hj)).2)
