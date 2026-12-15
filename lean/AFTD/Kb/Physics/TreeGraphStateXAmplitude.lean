import AFTD.Prelude

/-!
# tree_graph_state_x_amplitude

Topic: quantum_mechanics   Node: af7e32cbb442

Provenance: formalization of a published result. Source: arXiv:2602.03605, §2; arXiv:2612.15830

For a finite simple graph T on vertex set V and local measurement parameters z : V → ℂ, the X-basis graph state amplitude F_T(z) is the complex number given by the sum over all subsets S of V of (-1)^|E(T[S])| times the product over i in S of (1 - z_i) times the product over i in V \ S of (1 + z_i).
-/

open scoped Classical in
/-- The X-basis graph state amplitude polynomial F_T(z) on a finite simple graph T. -/
noncomputable def tree_graph_state_x_amplitude {V : Type*} [Fintype V]
    (T : SimpleGraph V) (z : V → ℂ) : ℂ := ∑ S : Finset V,
    ((-1 : ℂ) ^ (T.induce (S : Set V)).edgeFinset.card) *
    (∏ i ∈ S, (1 - z i)) *
    (∏ i ∈ (Finset.univ \ S), (1 + z i))
