import AFTD.Prelude

/-!
# simple_graph_algebraic_connectivity

Topic: graphs   Node: 95f1a2a7356a

Provenance: formalization of a published result. Source: arXiv:2612.13631:116; Fiedler (1973)

The algebraic connectivity of a finite simple graph G on vertex type V is the second smallest eigenvalue of its real Laplacian matrix L = D - A (evaluated at index Fintype.card V - 2 in the antitone-sorted eigenvalues sequence eigenvalues₀ when Fintype.card V ≥ 2, and 0 otherwise).
-/

/-- The algebraic connectivity (second smallest Laplacian eigenvalue) of a finite simple graph G. -/
noncomputable def simple_graph_algebraic_connectivity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ := if h : 2 ≤ Fintype.card V then
    (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩
  else 0
