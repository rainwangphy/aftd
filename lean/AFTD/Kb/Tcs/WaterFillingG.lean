import AFTD.Prelude
import AFTD.Kb.Tcs.KthLargest

/-!
# water_filling_g

Topic: approximation   Node: b2dc59a4c956

Provenance: formalization of a published result. Source: arXiv:2611.30731, Section 2, p. 3

The water-filling function g(x) on m machines for a vector x : Fin n → ℝ is the infimum of the sum of squared machine loads ∑_{i ∈ Fin m} L_i^2 over all load vectors L : Fin m → ℝ satisfying ∑_{i ∈ Fin m} L_i = ∑_{j ∈ Fin n} x_j and kth_largest x i.1 ≤ L_i for all i ∈ Fin m.
-/

/-- The water-filling function g(x) bounding machine load squares. -/
noncomputable def water_filling_g (m : ℕ) {n : ℕ} (x : Fin n → ℝ) : ℝ := sInf { s : ℝ | ∃ L : Fin m → ℝ,
    (∑ i : Fin m, L i = ∑ j : Fin n, x j) ∧
    (∀ i : Fin m, kth_largest x i.1 ≤ L i) ∧
    s = ∑ i : Fin m, (L i) ^ 2 }
