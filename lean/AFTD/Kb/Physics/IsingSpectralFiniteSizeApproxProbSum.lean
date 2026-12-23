import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphNonbacktrackingTransition
import AFTD.Kb.Tcs.SimpleGraphNonbacktrackingEdgeKemenyConstant

/-!
# ising_spectral_finite_size_approx_prob_sum

Topic: statistical_mechanics   Node: a9d0df339444

Provenance: helper lemma. folklore

For any graph G on n vertices and any degree d, the approximating weights q_G(k) for k = 0, ..., n sum to 1.
-/

/-- The approximating finite-size weights normalize to a probability distribution summing to 1. -/
theorem ising_spectral_finite_size_approx_prob_sum {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) :
    open Classical in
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
    let q_G := fun k : ℕ => weight k / total
    ∑ k ∈ Finset.range (n + 1), q_G k = 1 := by
  intro b a A B D K P I disc_trace S_G weight total q_G
  change ∑ k ∈ Finset.range (n + 1), (weight k / total) = 1
  rw [← Finset.sum_div]
  apply div_self
  have hpos : 0 < total := by
    apply Finset.sum_pos
    · intro i hi
      dsimp [weight]
      exact Real.exp_pos _
    · exact Finset.nonempty_range_add_one
  exact ne_of_gt hpos
