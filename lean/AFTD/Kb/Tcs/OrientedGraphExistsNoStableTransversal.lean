import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphIsOriented
import AFTD.Kb.Tcs.DigraphHasMaxPathOrder
import AFTD.Kb.Tcs.DigraphHasStableTransversal

/-!
# oriented_graph_exists_no_stable_transversal

Topic: graphs   Node: 94850bdf8899

Provenance: formalization of a published result. Source: arXiv:2611.36316 Question 5.5

Given a natural number ℓ, there exists a finite type V and an oriented graph D : Digraph V with maximum path order λ(D) = ℓ such that no stable set of D meets every longest path of D.
-/

/-- Existence of a finite oriented graph with maximum path order ℓ having no stable transversal of longest paths. -/
def oriented_graph_exists_no_stable_transversal (ℓ : ℕ) : Prop := ∃ (V : Type) (_ : Fintype V) (D : Digraph V), digraph_is_oriented D ∧ digraph_has_max_path_order D ℓ ∧ ¬ digraph_has_stable_transversal D
