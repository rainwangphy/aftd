import AFTD.Prelude

/-!
# simple_graph_laplacian_eigenvalue

Topic: graphs   Node: 1ce11853ed74

Provenance: original. Related work: Index convention of Pérez Álvaro and Shen, arXiv:2612.13631, Section 2. Extends simple_graph_algebraic_connectivity to every index.

For an implicit vertex type {V : Type*} with [Fintype V] [DecidableEq V], a graph (G : SimpleGraph V) with [DecidableRel G.Adj] and (j : ℕ), define a noncomputable real number. If h : j < Fintype.card V, evaluate (G.isHermitian_lapMatrix ℝ).eigenvalues₀ at the Fin (Fintype.card V) index ⟨Fintype.card V - 1 - j, by omega⟩. Otherwise return 0. Since Mathlib orders eigenvalues₀ antitonically, this is the combinatorial Laplacian eigenvalue at zero-based increasing index j, counted with multiplicity, with zero for an out-of-range index.
-/

/-- The combinatorial Laplacian eigenvalue at zero-based increasing index j, or zero outside the spectrum. -/
noncomputable def simple_graph_laplacian_eigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (j : ℕ) : ℝ := if h : j < Fintype.card V then
    (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨Fintype.card V - 1 - j, by omega⟩
  else 0
