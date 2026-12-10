import AFTD.Prelude

/-!
# graph_vol

Topic: graphs   Node: c8381b125383

Provenance: formalization of a published result. Source: arXiv:2612.13221, Section 1

For any subset S of vertices in a finite graph G, the volume vol(S) is the sum of degrees of vertices in S.
-/

open Finset in
/-- The volume of a vertex subset S in a graph G is the sum of degrees of vertices in S. -/
def graph_vol {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ := ∑ v ∈ S, G.degree v
