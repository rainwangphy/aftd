import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsFort

/-!
# simple_graph_fractional_zero_forcing_number

Topic: graphs   Node: 181420a4fca5

Provenance: formalization of a published result. Source: arXiv:2612.08785 Section 1 (2.1)

The fractional zero forcing number Z*(G) of a finite simple graph G is the minimum total weight of a nonnegative vertex weighting that covers every fort of G with weight at least 1.
-/

open scoped BigOperators in
/-- The fractional zero forcing number of a finite simple graph is the fractional transversal number of the fort hypergraph. -/
noncomputable def simple_graph_fractional_zero_forcing_number {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℝ := sInf { r : ℝ | ∃ w : V → ℝ, (∀ v, 0 ≤ w v) ∧
    (∀ F : Finset V, simple_graph_is_fort G (F : Set V) → 1 ≤ ∑ v ∈ F, w v) ∧
    r = ∑ v : V, w v }
