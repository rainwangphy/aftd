import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges

/-!
# matching_retention_rank_one_deficit

Topic: combinatorics   Node: 6f5dc1903c25

Provenance: helper lemma. OP-4566, experiment 86743 and the five-cycle in the OP-87 technique note. Obstruction to the rank-one estimate before saturation even when all majority sets contain edges.

On five points there is a hypergraph of nonempty edges with no matching of size three, in which every three-point set contains an edge yet fewer than half the subsets have matching number exactly one.
-/

namespace Retain.Cycle
open Finset
set_option maxRecDepth 6000

private def edges : Finset (Finset (Fin 5)) :=
  {{0,1},{1,2},{2,3},{3,4},{4,0}}

private def above (X : Finset (Fin 5)) : Prop := ∃ a ∈ edges, a ⊆ X
private instance (X : Finset (Fin 5)) : Decidable (above X) := by unfold above; infer_instance

private def pairs (X : Finset (Fin 5)) : Prop :=
  ∃ a ∈ edges, ∃ b ∈ edges, Disjoint a b ∧ a ⊆ X ∧ b ⊆ X
private instance (X : Finset (Fin 5)) : Decidable (pairs X) := by unfold pairs; infer_instance

private lemma count : cnt univ pairs = 6 ∧ cnt univ above = 21 := by
  unfold cnt
  decide +kernel

private lemma two {X : Finset (Fin 5)} (h : pairs X) : Pack edges X 2 := by
  obtain ⟨a,ha,b,hb,hd,hs,ht⟩ := h
  have hn : ∀ e ∈ edges, e.Nonempty := by decide
  exact extend ha (hn _ ha) hs (extend hb (hn _ hb) (subset_sdiff.mpr ⟨ht,hd.symm⟩) pack_zero)

end Retain.Cycle

open Finset Retain Retain.Cycle in
theorem matching_retention_rank_one_deficit :
    ∃ H : Finset (Finset (Fin 5)), (∀ e ∈ H, e.Nonempty) ∧
      (∀ X : Finset (Fin 5), 3 ≤ X.card → Pack H X 1) ∧
      (¬Pack H univ 3) ∧ 16 + total H univ 2 > total H univ 1 := by
  have hn : ∀ e ∈ edges, e.Nonempty := by decide
  refine ⟨edges, hn, ?_, ?_, ?_⟩
  · have hc : ∀ X ∈ (univ : Finset (Fin 5)).powerset, 3 ≤ X.card → above X := by decide +kernel
    intro X hx
    obtain ⟨a,ha,hs⟩ := hc X (mem_powerset.mpr (subset_univ _)) hx
    exact extend ha (hn _ ha) hs pack_zero
  · have hnone : ∀ a ∈ edges, ∀ b ∈ edges, ∀ c ∈ edges,
        ¬ (Disjoint a b ∧ Disjoint a c ∧ Disjoint b c) := by decide +kernel
    intro h
    obtain ⟨M,hc,hm,hd⟩ := pack_iff.mp h
    obtain ⟨a,b,c,ha,hb,hc',hab,hac,hbc⟩ := two_lt_card_iff.mp hc
    exact hnone a (hm a ha).1 b (hm b hb).1 c (hm c hc').1
      ⟨hd a ha b hb hab,hd a ha c hc' hac,hd b hb c hc' hbc⟩
  · have h1 : total edges univ 1 ≤ cnt univ above := by
      apply cnt_le
      intro X _ h
      obtain ⟨a,ha,hs,_⟩ := pick h
      exact ⟨a,ha,hs⟩
    have h2 : cnt univ pairs ≤ total edges univ 2 := cnt_le fun _ _ h => two h
    have hc := Retain.Cycle.count
    omega
