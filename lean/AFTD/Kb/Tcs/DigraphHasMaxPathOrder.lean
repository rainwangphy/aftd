import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphIsPath

/-!
# digraph_has_max_path_order

Topic: graphs   Node: 3430e2f35fb9

Provenance: formalization of a published result. Source: arXiv:2611.36316 Section 1

A digraph D has maximum path order λ(D) = ℓ if the maximum order of a directed path in D is ℓ.
-/

/-- The maximum path order of D is ℓ if there is a path of order ℓ and no path has order greater than ℓ. -/
def digraph_has_max_path_order {V : Type*} (D : Digraph V) (ℓ : ℕ) : Prop := (∃ p : List V, digraph_is_path D p ∧ p.length = ℓ) ∧ (∀ p : List V, digraph_is_path D p → p.length ≤ ℓ)
