import AFTD.Prelude
import AFTD.Kb.Tcs.TransversalHallDeficiencyLeafPartition
import AFTD.Kb.Tcs.TransversalHallMatchedDisjointLeavesSaturation
import AFTD.Kb.Tcs.FinsetTransversalNumber

/-!
# transversal_linear_hall_leaf_promotion

Topic: combinatorics   Node: f5612142f03f

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

From any finite core C with any prior promotion H and remaining disjoint leaves, one can promote at most |C| more leaves so that the transversal number is exactly the remaining leaf count plus the transversal number of the unexposed rows.
-/

open Finset in
open scoped Classical in
theorem transversal_linear_hall_leaf_promotion {V : Type*} [Fintype V] [DecidableEq V] (C H L : Finset (Finset V))
    (hc : ∀ E ∈ C, E.Nonempty) (hh : ∀ E ∈ H, E.Nonempty) (hl : ∀ E ∈ L, E.Nonempty)
    (dl : (L : Set (Finset V)).PairwiseDisjoint id)
    (cross : ∀ E ∈ H, ∀ B ∈ L, Disjoint E B) :
    ∃ P ⊆ L, P.card ≤ C.card ∧
      finset_transversal_number (C ∪ H ∪ L) = (L \ P).card +
        finset_transversal_number ((C ∪ H ∪ P).filter (fun E => ∀ B ∈ L \ P, Disjoint E B)) := by
  classical
  let N (E : Finset V) := L.filter (fun B => ¬ Disjoint E B)
  obtain ⟨S,hSC,cost,hall⟩ := transversal_hall_deficiency_leaf_partition C N
  let P := S.biUnion N
  have pl : P ⊆ L := by
    intro B hB
    obtain ⟨E,_,h⟩ := mem_biUnion.mp hB
    exact (mem_filter.mp h).1
  refine ⟨P,pl,cost.trans (card_le_card hSC),?_⟩
  have total : C ∪ H ∪ P ∪ (L \ P) = C ∪ H ∪ L := by
    ext E
    simp only [mem_union,mem_sdiff]
    by_cases h : E ∈ P
    · simp [h,pl h]
    · simp [h]
  rw [←total]
  apply transversal_hall_matched_disjoint_leaves_saturation
  · intro E h
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · exact hc E h
      · exact hh E h
    · exact hl E (pl h)
  · exact fun E h => hl E (mem_sdiff.mp h).1
  · exact fun _ h₁ _ h₂ ne => dl (mem_sdiff.mp h₁).1 (mem_sdiff.mp h₂).1 ne
  · intro T inc
    have ts : T ⊆ C \ S := by
      intro E hE
      obtain ⟨eC,B,hB,meet⟩ := mem_filter.mp (inc hE)
      have bL := (mem_sdiff.mp hB).1
      have bP := (mem_sdiff.mp hB).2
      have sE : E ∉ S := by
        intro eS
        exact bP (mem_biUnion.mpr ⟨E,eS,mem_filter.mpr ⟨bL,meet⟩⟩)
      refine mem_sdiff.mpr ⟨?_,sE⟩
      rcases mem_union.mp eC with eCH|eP
      · rcases mem_union.mp eCH with eC|eH
        · exact eC
        · exact (meet (cross E eH B bL)).elim
      · have ne : E ≠ B := fun he => bP (he ▸ eP)
        exact (meet (dl (pl eP) bL ne)).elim
    have h := hall T ts
    refine h.trans (card_le_card ?_)
    intro B hB
    obtain ⟨hN,hP⟩ := mem_sdiff.mp hB
    obtain ⟨E,he,hb⟩ := mem_biUnion.mp hN
    obtain ⟨hL,hMeet⟩ := mem_filter.mp hb
    exact mem_biUnion.mpr ⟨E,he,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hL,hP⟩,hMeet⟩⟩
