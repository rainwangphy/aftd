import AFTD.Prelude
import AFTD.Kb.Tcs.Multigraph

/-!
# multigraph_cut_size

Topic: combinatorics   Node: ef2c26d33c56

Provenance: formalization of a published result. Source: arXiv:2612.07810, Section 5

For a multigraph G on a finite vertex type V, the cut size |δ(S)| of a subset S is the sum of edge multiplicities G.mult u v over all u ∈ S and v ∉ S.
-/

/-- The size of the cut δ(S) in a multigraph: the total multiplicity of edges crossing between S and Sᶜ. -/
def multigraph_cut_size {V : Type*} [Fintype V] [DecidableEq V] (G : Multigraph V) (S : Finset V) : ℕ := ∑ u ∈ S, ∑ v ∈ Sᶜ, G.mult u v
