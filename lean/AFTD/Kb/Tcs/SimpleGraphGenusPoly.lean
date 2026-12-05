import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphRotationGenus
import AFTD.Kb.Tcs.SimpleGraphIsRotationSystem

/-!
# simple_graph_genus_poly

Topic: combinatorics   Node: 3faee18e52dc

Provenance: formalization of a published result. Source: J. L. Gross, D. P. Robbins, and T. W. Tucker, Genus distributions for bouquets of circles, 1989

For a finite simple graph G on a finite type V with decidable adjacency, simple_graph_genus_poly G is the real polynomial in Polynomial ℝ defined as the sum over all rotation systems σ of G (dart permutations satisfying simple_graph_is_rotation_system G σ) in Finset.univ.filter (simple_graph_is_rotation_system G) of Polynomial.X ^ (simple_graph_rotation_genus G σ).
-/

open Classical in
/-- The real genus polynomial of a finite simple graph counting rotation systems by genus. -/
noncomputable def simple_graph_genus_poly {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Polynomial ℝ :=
  ∑ σ ∈ Finset.univ.filter (simple_graph_is_rotation_system G),
    Polynomial.X ^ (simple_graph_rotation_genus G σ)
