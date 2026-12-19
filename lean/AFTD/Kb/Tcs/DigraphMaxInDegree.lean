import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphInDegree

/-!
# digraph_max_in_degree

Topic: combinatorics   Node: eefb4992e5d1

Provenance: formalization of a published result. Source: arXiv:2612.28217, Definition 2.1

The maximum in-degree of a finite directed graph D is the maximum of the in-degrees of its vertices.
-/

/-- The maximum in-degree of a finite directed graph. -/
noncomputable def digraph_max_in_degree {V : Type*} [Fintype V] (D : Digraph V) : ℕ := open Classical in Finset.sup Finset.univ (fun v => digraph_in_degree D v)
