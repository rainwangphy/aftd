import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphIsPath

/-!
# digraph_is_longest_path

Topic: graphs   Node: 0d29c56e55f1

Provenance: formalization of a published result. Source: arXiv:2611.36316 Section 1

A directed path P in a digraph D is a longest path if it has maximum order among all directed paths in D.
-/

/-- A directed path in D is a longest path if no directed path in D has strictly greater length. -/
def digraph_is_longest_path {V : Type*} (D : Digraph V) (p : List V) : Prop := digraph_is_path D p ∧ ∀ q : List V, digraph_is_path D q → q.length ≤ p.length
