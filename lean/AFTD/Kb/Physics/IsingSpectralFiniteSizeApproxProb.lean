import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphNonbacktrackingTransition
import AFTD.Kb.Tcs.SimpleGraphNonbacktrackingEdgeKemenyConstant

/-!
# ising_spectral_finite_size_approx_prob

Topic: statistical_mechanics   Node: 65d47bec453b

Provenance: formalization of a published result. Source: arXiv:2603.28702

Given an implicit natural number n, a natural number d, a simple graph G on the canonical vertex type Fin n, and a natural number k : ℕ, ising_spectral_finite_size_approx_prob d G k is the real number weight(k) / total, where weight(j) = Real.exp (-a * x_j^4 + (n : ℝ)^(-(1/2 : ℝ)) * ((B - A * S_G) * x_j^2 - D * x_j^6)), total = ∑ j ∈ Finset.range (n + 1), weight(j), x_j = (2 * (j : ℝ) - (n : ℝ)) * (n : ℝ)^(-(3/4 : ℝ)), S_G = (K - ((n * d : ℝ) - 1)) / 2 - Matrix.trace (P * (b • (1 : Matrix G.Dart G.Dart ℝ) - P)⁻¹), K is simple_graph_nonbacktracking_edge_kemeny_constant G, P is simple_graph_nonbacktracking_transition G on G.Dart, b = (d : ℝ) - 1, a = b * ((d : ℝ) - 2) / (12 * (d : ℝ)^2), A = ((d : ℝ) - 2) / (d : ℝ), B = 1 / 2 + ((d : ℝ) - 2) / (2 * (d : ℝ)^2), and D = b * ((d : ℝ) - 2) * ((d : ℝ)^2 + 3 * (d : ℝ) - 3) / (30 * (d : ℝ)^4).
-/

/-- Approximating probability distribution q_G(k) incorporating the spectral finite-size correction S_G. -/
noncomputable def ising_spectral_finite_size_approx_prob {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ) : ℝ := open Classical in
  let b : ℝ := (d : ℝ) - 1
  let a : ℝ := b * ((d : ℝ) - 2) / (12 * (d : ℝ) ^ 2)
  let A : ℝ := ((d : ℝ) - 2) / (d : ℝ)
  let B : ℝ := 1 / 2 + ((d : ℝ) - 2) / (2 * (d : ℝ) ^ 2)
  let D : ℝ := b * ((d : ℝ) - 2) * ((d : ℝ) ^ 2 + 3 * (d : ℝ) - 3) / (30 * (d : ℝ) ^ 4)
  let K := simple_graph_nonbacktracking_edge_kemeny_constant G
  let P : Matrix G.Dart G.Dart ℝ := fun d₁ d₂ => simple_graph_nonbacktracking_transition G d₁ d₂
  let I : Matrix G.Dart G.Dart ℝ := 1
  let disc_trace := Matrix.trace (P * (b • I - P)⁻¹)
  let S_G := (K - ((n * d : ℝ) - 1)) / 2 - disc_trace
  let weight := fun j : ℕ =>
    let x_j : ℝ := (2 * (j : ℝ) - (n : ℝ)) * ((n : ℝ) ^ (-(3 / 4 : ℝ)))
    Real.exp (-a * x_j ^ 4 + ((n : ℝ) ^ (-(1 / 2 : ℝ))) * ((B - A * S_G) * x_j ^ 2 - D * x_j ^ 6))
  let total := ∑ j ∈ Finset.range (n + 1), weight j
  weight k / total
