import AFTD.Prelude
import AFTD.Kb.Tcs.DirectedHasWalkBetween

/-!
# directed_in_ball

Topic: graphs   Node: b56b872c08e9

Provenance: helper lemma. step towards directed_cycle_length_bound_from_min_indegree

The positive in-ball of radius j at v: the vertices u ≠ v of G that reach v by a directed walk of some length l with 1 ≤ l ≤ j.
-/

/-- The positive in-ball of radius j at v: vertices u ≠ v having a directed walk to v of some length 1 ≤ l ≤ j. -/
noncomputable def directed_in_ball {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    (j : ℕ) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun u => u ≠ v ∧ directed_has_walk_between G j u v)
