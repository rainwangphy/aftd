import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphIsLongestPath
import AFTD.Kb.Tcs.DigraphIsStableSet

/-!
# digraph_has_stable_transversal

Topic: graphs   Node: 3a4e7b1da852

Provenance: formalization of a published result. Source: arXiv:2611.36316 Section 1

A digraph D : Digraph V has a stable transversal of longest paths if there exists a stable set S of D that intersects every longest path p of D.
-/

/-- A digraph D has a stable transversal of longest paths if some stable set meets every longest path. -/
def digraph_has_stable_transversal {V : Type*} (D : Digraph V) : Prop := ∃ S : Set V, digraph_is_stable_set D S ∧ ∀ p : List V, digraph_is_longest_path D p → ∃ v ∈ p, v ∈ S
