import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphIsLocatingSet
import AFTD.Kb.Tcs.DigraphIsDominating

/-!
# digraph_is_locating_dominating

Topic: graphs   Node: 84a44d232b8b

Provenance: formalization of a published result. Source: arXiv:2612.30319, Section 4

For a directed graph D of type Digraph V on a type V, a subset S of vertices is locating-dominating (digraph_is_locating_dominating D S) if S is both a locating set (digraph_is_locating_set D S) and a dominating set (digraph_is_dominating D S) of D.
-/

/-- A subset of vertices in a directed graph is locating-dominating if it is both locating and dominating. -/
def digraph_is_locating_dominating {V : Type*} (D : Digraph V) (S : Set V) : Prop := digraph_is_locating_set D S ∧ digraph_is_dominating D S
