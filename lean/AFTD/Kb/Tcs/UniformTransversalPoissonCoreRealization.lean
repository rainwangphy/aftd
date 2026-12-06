import AFTD.Prelude
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.TransversalExposedRowsDisjointLeavesSaturationFormula
import AFTD.Kb.Tcs.UniformTransversalWeightSupportFormula
import AFTD.Kb.Tcs.UniformTransversalQuantitativePoissonCoreRealization

/-!
# uniform_transversal_poisson_core_realization

Topic: combinatorics   Node: 5222c6c3ee67

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

Every finite uniform core with a designated set of colors has its Poisson-marked weight as a limit of weights of uniform finite row families of exactly the core row count minus the transversal number of its unexposed rows in deficit. The realization permits the empty core.
-/

open Finset in
open scoped Classical in
theorem uniform_transversal_poisson_core_realization {V : Type*} [Fintype V] [DecidableEq V]
    (s : ℕ) (hs : 0 < s) (F : Finset (Finset V)) (hF : ∀ E∈F,E.card=s)
    (D : Finset V) (ε : ℝ) (he : 0 < ε) :
    ∃ (N r : ℕ) (G : Finset (Finset (Fin N))), 0 < r ∧ (∀ E∈G,E.card=r) ∧
      G.card - finset_transversal_number G = F.card - finset_transversal_number (F.filter (fun E => Disjoint E D)) ∧
      |uniform_minimal_transversal_weight r G - poisson_leaf_core_objective s F D| < ε := by
  exact TransversalRealization.realization s hs F hF D ε he
