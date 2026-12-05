import AFTD.Prelude
import AFTD.Kb.Tcs.SingleLeafPoissonCoreLowerBound
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.LeafSequentialCoreMarking
import AFTD.Kb.Tcs.LeafForwardInductionConditional
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight

/-!
# disjoint_leaves_poisson_core_lower_bound

Topic: combinatorics   Node: 249759df27b6

Provenance: helper lemma. Quantitative many-leaf replacement for arXiv:2612.00371v1, Conjecture 8.2.

For a finite family F of rows of size at most s and a finite pairwise-disjoint collection L of s-element leaves, independently mark every leaf color visible to F with probability 1-exp(-1/s), and take the expected minimal-transversal weight of the core rows missed by the marks after deleting all leaf colors. This expectation minus half the sum, over leaves B, of (|B intersect union F|/s)^2 is at most the weight of F union L. This permits empty core rows, leaves repeated in F, and no leaves.
-/

theorem disjoint_leaves_poisson_core_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (s : ℕ) (hs : 0 < s) (F L : Finset (Finset V))
    (hF : ∀ E ∈ F, E.card ≤ s) (hL : ∀ B ∈ L, B.card = s)
    (hdis : (L : Set (Finset V)).PairwiseDisjoint id) :
    TransversalLeaf.marking s (TransversalLeaf.visible F (L.biUnion id))
      (TransversalLeaf.value s F (L.biUnion id)) -
      ∑ B ∈ L, ((((B ∩ F.biUnion id).card : ℝ) / s) ^ 2) / 2 ≤
      uniform_minimal_transversal_weight s (F ∪ L) := by
  exact leaf_forward_induction_conditional s hs (leaf_sequential_core_marking s) L F hF hL hdis
