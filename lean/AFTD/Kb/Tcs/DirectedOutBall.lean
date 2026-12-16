import AFTD.Prelude
import AFTD.Kb.Tcs.DirectedHasWalkBetween

/-!
# directed_out_ball

Topic: graphs   Node: ab7e2635a512

Provenance: helper lemma. step towards directed_cycle_length_bound_from_min_indegree

The positive out-ball of radius j at v: the vertices w ≠ v reachable from v by a directed walk of some length l with 1 ≤ l ≤ j.
-/

/-- The positive out-ball of radius j at v: vertices w ≠ v reachable from v by a directed walk of some length 1 ≤ l ≤ j. -/
noncomputable def directed_out_ball {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    (j : ℕ) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w => w ≠ v ∧ directed_has_walk_between G j v w)
