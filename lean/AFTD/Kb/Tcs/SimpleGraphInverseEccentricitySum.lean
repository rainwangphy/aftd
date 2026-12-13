import AFTD.Prelude

/-!
# simple_graph_inverse_eccentricity_sum

Topic: graphs   Node: 1a06729a7054

Provenance: formalization of a published result. Source: arXiv:2612.16448 (Extremal Trees for Degree-Eccentricity Indices), Sec. 1: the inverse connective eccentricity index. Same quantity as the knowledge-base definition inverse_connective_eccentricity_index, with the degree written as Set.ncard of the neighbour set so that no DecidableRel instance is needed.

For a simple graph G on a finite vertex type V (in any universe, `V : Type*`, with `[Fintype V]` and no decidability assumptions), the rational number ∑ v : V, ((G.eccent v).toNat : ℚ) / ((G.neighborSet v).ncard : ℚ): the sum over all vertices of the eccentricity (Mathlib's `SimpleGraph.eccent`, an extended natural, sent to ℕ by `ENat.toNat`) divided by the degree (the `Set.ncard` of the neighbour set), with Lean's convention x / 0 = 0.
-/

/-- The inverse connective eccentricity index ∑ ecc(v)/deg(v), stated without decidability instances. -/
noncomputable def simple_graph_inverse_eccentricity_sum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℚ := ∑ v : V, ((G.eccent v).toNat : ℚ) / ((G.neighborSet v).ncard : ℚ)
