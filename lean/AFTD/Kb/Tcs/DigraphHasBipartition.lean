import AFTD.Prelude

/-!
# digraph_has_bipartition

Topic: graphs   Node: e0fb84a3c59f

Provenance: formalization of a published result. Source: arXiv:2612.24977, line 115

A finite directed graph D admits a (k₁, k₂)-bipartition if its vertex set can be partitioned into two nonempty disjoint subsets R and B such that every vertex in R has at least k₁ out-neighbors in R, and every vertex in B has at least k₂ out-neighbors in B.
-/

/-- A directed graph admits a (k₁, k₂)-bipartition if its vertices can be partitioned into nonempty sets R and B inducing minimum out-degrees at least k₁ and k₂ respectively. -/
def digraph_has_bipartition {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (k₁ k₂ : ℕ) : Prop := ∃ (R B : Finset V), R.Nonempty ∧ B.Nonempty ∧ Disjoint R B ∧ R ∪ B = Finset.univ ∧
    (∀ u ∈ R, k₁ ≤ (R.filter (D.Adj u)).card) ∧
    (∀ v ∈ B, k₂ ≤ (B.filter (D.Adj v)).card)
