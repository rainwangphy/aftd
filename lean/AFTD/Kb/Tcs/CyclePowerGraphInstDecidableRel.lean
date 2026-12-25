import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerGraph

/-!
# cycle_power_graph_instDecidableRel

Topic: graphs   Node: 98275fbabb89

Provenance: helper lemma. step towards rainbow_indep_diagonal_max_degree

The adjacency relation of the cycle power graph is decidable.
-/

/-- Decidability of adjacency in the cycle power graph, so that degrees and maxDegree are computable. -/
instance cycle_power_graph_instDecidableRel (t n : ℕ) :
    DecidableRel (cyclePowerGraph t n).Adj := fun x y => inferInstanceAs
    (Decidable (∃ j : Fin t, 1 ≤ j.val ∧ (y = x + (j.val : ZMod (t * n)) ∨ x = y + (j.val : ZMod (t * n)))))
