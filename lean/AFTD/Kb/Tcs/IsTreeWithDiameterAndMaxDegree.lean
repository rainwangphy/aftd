import AFTD.Prelude

/-!
# is_tree_with_diameter_and_max_degree

Topic: graphs   Node: 70055557d939

Provenance: original. Related work: OP-3543, a question posed here: arXiv:2612.16448 (Extremal Trees for Degree-Eccentricity Indices), Lemma 3.1, Proposition 4.6 and Theorem 4.9 solve the maximum of the inverse connective eccentricity index over trees of given order and maximum degree by changing the diameter; Remark 4.8 leaves the prescribed-diameter comparison outside the argument. This is the class over which the index is maximized.

For a simple graph G on a vertex type V (in any universe, `V : Type*`, no instances) and natural numbers D, Δ (in this order: G, D, Δ), the proposition G.IsTree ∧ G.diam = D ∧ (∀ v : V, (G.neighborSet v).ncard ≤ Δ) ∧ ∃ v : V, (G.neighborSet v).ncard = Δ: G is a tree, its diameter (Mathlib's `SimpleGraph.diam`, a natural number) is D, every vertex has degree at most Δ and some vertex has degree exactly Δ, degrees being `Set.ncard` of neighbour sets.
-/

/-- G is a tree of diameter D and maximum degree exactly Δ. -/
def is_tree_with_diameter_and_max_degree {V : Type*} (G : SimpleGraph V) (D Δ : ℕ) : Prop := G.IsTree ∧ G.diam = D ∧ (∀ v : V, (G.neighborSet v).ncard ≤ Δ) ∧ ∃ v : V, (G.neighborSet v).ncard = Δ
