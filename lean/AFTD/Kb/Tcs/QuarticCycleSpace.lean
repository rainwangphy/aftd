import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount

/-!
# quarticCycleSpace

Topic: graphs   Node: e96191a649d3

Provenance: original. Related work: arXiv:2601.01234

For a finite type I with decidable equality and a simple graph G on I with decidable adjacency, the additive subgroup quarticCycleSpace G of G.edgeSet → ℤ consists of all functions z : G.edgeSet → ℤ such that for every vertex u : I, the sum of z e over all edges e ∈ Q3798Graph.star G u is 0.
-/

open scoped Classical in
attribute [local instance] Classical.propDecidable in
/-- The integer cycle lattice quarticCycleSpace G: edge vectors with zero net sum at every vertex. -/
noncomputable def quarticCycleSpace {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] : AddSubgroup (G.edgeSet → ℤ) where
  carrier := {z | ∀ u : I, ∑ e ∈ Q3798Graph.star G u, z e = 0}
  add_mem' := by
    intro a b ha hb u
    simp only [Pi.add_apply]
    rw [Finset.sum_add_distrib, ha u, hb u, add_zero]
  zero_mem' := by
    intro u
    simp only [Pi.zero_apply, Finset.sum_const_zero]
  neg_mem' := by
    intro a ha u
    simp only [Pi.neg_apply]
    rw [Finset.sum_neg_distrib, ha u, neg_zero]
