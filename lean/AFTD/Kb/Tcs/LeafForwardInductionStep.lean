import AFTD.Prelude
import AFTD.Kb.Tcs.SingleLeafPoissonCoreLowerBound
import AFTD.Kb.Tcs.LeafResidualUnionDisjoint
import AFTD.Kb.Tcs.LeafResidualSupportSubset
import AFTD.Kb.Tcs.LeafErrorMono
import AFTD.Kb.Tcs.LeafMarkingMono
import AFTD.Kb.Tcs.LeafMarkingSubConst
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.LeafError
import AFTD.Kb.Tcs.PoissonLeafCoreObjective

/-!
# leaf_forward_induction_step

Topic: combinatorics   Node: f98dd1b46ef7

Provenance: helper lemma. Finite independent marking reduction for arXiv:2612.00371v1, Conjecture 8.2.

Given the exact sequential-marking identity and the induction hypothesis on each first-leaf residual, the simultaneous-leaf bound holds for one additional leaf.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
open Finset TransversalLeaf
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem leaf_forward_induction_step
    (s : ℕ) (hs : 0 < s) (F L : Finset (Finset V)) (B : Finset V)
    (hb : B.card = s) (hF : ∀ E ∈ F, E.card ≤ s)
    (hL : ∀ E ∈ L, E.card = s) (hB : B ∉ L)
    (hBL : ∀ E ∈ L, Disjoint B E)
    (hseq : ∀ (F : Finset (Finset V)) (B C : Finset V), Disjoint B C →
      TransversalLeaf.marking s (TransversalLeaf.visible F (B ∪ C))
          (TransversalLeaf.value s F (B ∪ C)) =
        TransversalLeaf.marking s (TransversalLeaf.visible F B) (fun Q =>
          TransversalLeaf.marking s (TransversalLeaf.visible (TransversalLeaf.residual F B Q) C)
            (TransversalLeaf.value s (TransversalLeaf.residual F B Q) C)))
    (hIH : ∀ Q ⊆ TransversalLeaf.visible F B,
      TransversalLeaf.marking s
          (TransversalLeaf.visible (TransversalLeaf.residual F B Q) (L.biUnion id))
          (TransversalLeaf.value s (TransversalLeaf.residual F B Q) (L.biUnion id)) -
        leaf_error s (TransversalLeaf.residual F B Q) L ≤
          uniform_minimal_transversal_weight s (TransversalLeaf.residual F B Q ∪ L)) :
    TransversalLeaf.marking s (TransversalLeaf.visible F ((insert B L).biUnion id))
      (TransversalLeaf.value s F ((insert B L).biUnion id)) -
      leaf_error s F (insert B L) ≤
      uniform_minimal_transversal_weight s (F ∪ insert B L) := by
  classical
  have hBC : Disjoint B (L.biUnion id) := by
    rw [Finset.disjoint_biUnion_right]
    intro E hE
    exact hBL E hE
  have hFL : ∀ E ∈ F ∪ L, E.card ≤ s := by
    intro E hE
    rcases Finset.mem_union.mp hE with hE | hE
    · exact hF E hE
    · exact (hL E hE).le
  have hvis : TransversalLeaf.visible (F ∪ L) B = TransversalLeaf.visible F B := by
    unfold TransversalLeaf.visible
    rw [Finset.union_biUnion, Finset.inter_union_distrib_left,
      Finset.disjoint_iff_inter_eq_empty.mp hBC, Finset.union_empty]
  have hp : ∀ Q ⊆ TransversalLeaf.visible F B,
      TransversalLeaf.marking s
          (TransversalLeaf.visible (TransversalLeaf.residual F B Q) (L.biUnion id))
          (TransversalLeaf.value s (TransversalLeaf.residual F B Q) (L.biUnion id)) -
        leaf_error s F L ≤ TransversalLeaf.value s (F ∪ L) B Q := by
    intro Q hQ
    have hQB : Q ⊆ B := hQ.trans Finset.inter_subset_left
    have he : leaf_error s (TransversalLeaf.residual F B Q) L ≤ leaf_error s F L :=
      leaf_error_mono s _ _ _ (leaf_residual_support_subset F B Q)
    have hres := leaf_residual_union_disjoint F L B Q hQB (fun E hE => (hBL E hE).symm)
    change TransversalLeaf.marking s
        (TransversalLeaf.visible (TransversalLeaf.residual F B Q) (L.biUnion id))
        (TransversalLeaf.value s (TransversalLeaf.residual F B Q) (L.biUnion id)) -
      leaf_error s F L ≤
        uniform_minimal_transversal_weight s (TransversalLeaf.residual (F ∪ L) B Q)
    rw [hres]
    linarith [hIH Q hQ]
  have hout := leaf_marking_mono s (TransversalLeaf.visible F B) _ _ hp
  rw [leaf_marking_sub_const, ← hseq F B (L.biUnion id) hBC] at hout
  have hone := single_leaf_poisson_core_lower_bound s hs (F ∪ L) B hb hFL
  unfold poisson_leaf_core_objective at hone
  rw [hvis] at hone
  have hcost : B ∩ (F ∪ L).biUnion id = B ∩ F.biUnion id := hvis
  rw [hcost] at hone
  have hunion : insert B (F ∪ L) = F ∪ insert B L := by ext E; simp
  rw [hunion] at hone
  simp only [Finset.biUnion_insert, id_eq, leaf_error, Finset.sum_insert hB]
  simp only [leaf_error] at hout
  linarith
