import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphNonbacktrackingTransition
import AFTD.Kb.Tcs.SimpleGraphNonbacktrackingEdgeKemenyConstant

/-!
# ising_spectral_finite_size_S

Topic: statistical_mechanics   Node: acb4ee711b48

Provenance: formalization of a published result. Source: arXiv:2603.28702

Given an implicit natural number n, a natural number d, and a simple graph G on the canonical vertex type Fin n, ising_spectral_finite_size_S d G is the real number ((K - ((n * d : ℝ) - 1)) / 2) - Matrix.trace (P * (((d : ℝ) - 1) • (1 : Matrix G.Dart G.Dart ℝ) - P)⁻¹), where P is the matrix on G.Dart with entries simple_graph_nonbacktracking_transition G d₁ d₂, and K is simple_graph_nonbacktracking_edge_kemeny_constant G.
-/

/-- The spectral finite-size statistic S_G from the nonbacktracking Kemeny invariant and resolvent trace. -/
noncomputable def ising_spectral_finite_size_S {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) : ℝ := open Classical in
  let b : ℝ := (d : ℝ) - 1
  let K := simple_graph_nonbacktracking_edge_kemeny_constant G
  let P : Matrix G.Dart G.Dart ℝ := fun d₁ d₂ => simple_graph_nonbacktracking_transition G d₁ d₂
  let I : Matrix G.Dart G.Dart ℝ := 1
  let disc_trace := Matrix.trace (P * (b • I - P)⁻¹)
  (K - ((n * d : ℝ) - 1)) / 2 - disc_trace
