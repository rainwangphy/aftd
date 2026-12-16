import AFTD.Prelude
import AFTD.Kb.Tcs.IsDirectedCycle

/-!
# has_directed_short_cycle

Topic: graphs   Node: 3bf28c26bd11

Provenance: helper lemma. step towards directed_cycle_length_bound_from_min_indegree

G has a directed cycle whose length L satisfies 2 ≤ L ≤ K.
-/

/-- G has a directed cycle of some length L with 2 ≤ L ≤ K. -/
def has_directed_short_cycle {V : Type*} (G : Digraph V) (K : ℕ) : Prop := ∃ L, 2 ≤ L ∧ L ≤ K ∧ ∃ f : Fin L → V, is_directed_cycle G L f
