import AFTD.Prelude
import AFTD.Kb.Tcs.LeafForwardInductionStep
import AFTD.Kb.Tcs.LeafResidualCardLe
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.LeafError

/-!
# leaf_forward_induction_conditional

Topic: combinatorics   Node: 95cb26ed152f

Provenance: helper lemma. Finite independent marking reduction for arXiv:2612.00371v1, Conjecture 8.2.

The simultaneous-leaf lower bound follows by induction from the exact sequential-marking identity.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
open Finset TransversalLeaf
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem leaf_forward_induction_conditional
    (s : ℕ) (hs : 0 < s)
    (hseq : ∀ (F : Finset (Finset V)) (B C : Finset V), Disjoint B C →
      TransversalLeaf.marking s (TransversalLeaf.visible F (B ∪ C))
          (TransversalLeaf.value s F (B ∪ C)) =
        TransversalLeaf.marking s (TransversalLeaf.visible F B) (fun Q =>
          TransversalLeaf.marking s (TransversalLeaf.visible (TransversalLeaf.residual F B Q) C)
            (TransversalLeaf.value s (TransversalLeaf.residual F B Q) C)))
    (L : Finset (Finset V)) :
    ∀ (F : Finset (Finset V)),
      (∀ E ∈ F, E.card ≤ s) → (∀ B ∈ L, B.card = s) →
      (L : Set (Finset V)).PairwiseDisjoint id →
      TransversalLeaf.marking s (TransversalLeaf.visible F (L.biUnion id))
        (TransversalLeaf.value s F (L.biUnion id)) - leaf_error s F L ≤
        uniform_minimal_transversal_weight s (F ∪ L) := by
  classical
  induction L using Finset.induction with
  | empty =>
      intro F hF hL hdis
      simp [TransversalLeaf.marking, TransversalLeaf.visible, TransversalLeaf.value,
        TransversalLeaf.residual, leaf_error]
  | @insert B L hB ih =>
      intro F hF hL hdis
      have hb : B.card = s := hL B (by simp)
      have hL' : ∀ E ∈ L, E.card = s := by
        intro E hE
        exact hL E (by simp [hE])
      have hdis' : (L : Set (Finset V)).PairwiseDisjoint id :=
        hdis.subset (by rw [Finset.coe_insert]; exact Set.subset_insert _ _)
      have hBL : ∀ E ∈ L, Disjoint B E := by
        intro E hE
        exact hdis (by simp) (by simp [hE]) (fun h => hB (h ▸ hE))
      apply leaf_forward_induction_step s hs F L B hb hF hL' hB hBL hseq
      intro Q hQ
      exact ih (TransversalLeaf.residual F B Q)
        (leaf_residual_card_le s F B Q hF) hL' hdis'
