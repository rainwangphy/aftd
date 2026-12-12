import AFTD.Prelude
import AFTD.Kb.Tcs.WeightedSatClause
import AFTD.Kb.Tcs.MaxSatCliqueSdpSolution

/-!
# max_sat_two_branch_rounding

Topic: approximation   Node: 9957ac16d9a1

Provenance: formalization of a published result. Source: arXiv:2612.14603, A Self-Contained 4/5-Approximation for General Weighted MAX-SAT, Appendix A.2 (explicitAlg45; the event `gwAssign g = σ0` is written pointwise, `σ i == σ0 i` as an equality, and y_i unfolded)

With n : ℕ and F : List (WeightedSatClause n) implicit, takes in this order sol : MaxSatCliqueSdpSolution F and an assignment σ : Fin n → Bool, and returns the real number (11/50) · ∏_{i : Fin n} (if σ i then y_i else 1 − y_i) + (39/50) · ∑ over σ0 : Fin n → Bool of μ.real(S_σ0) · ∏_{i : Fin n} (if σ i = σ0 i then 399/500 else 1 − 399/500), where y_i = (1 + dotProduct sol.v0 (sol.v i)) / 2, μ is the product measure Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1) on Fin (n + 1) → ℝ, μ.real is its real-valued measure, and S_σ0 is the set of g : Fin (n + 1) → ℝ such that for every i : Fin n, σ0 i = true exactly when (0 ≤ dotProduct g sol.v0 ↔ 0 ≤ dotProduct g (sol.v i)) (written σ0 i = decide (...)). It is the probability that the two-branch rounding (independent rounding with probability 11/50; hyperplane rounding relative to v0 followed by independent bit flips with probability 101/500 each, with probability 39/50) outputs σ.
-/

noncomputable def max_sat_two_branch_rounding {n : ℕ} {F : List (WeightedSatClause n)} (sol : MaxSatCliqueSdpSolution F) (σ : Fin n → Bool) : ℝ :=
  (11 / 50 : ℝ) * (∏ i : Fin n, if σ i then (1 + dotProduct sol.v0 (sol.v i)) / 2 else 1 - (1 + dotProduct sol.v0 (sol.v i)) / 2) +
  (39 / 50 : ℝ) * (∑ σ0 : Fin n → Bool,
    (MeasureTheory.Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.gaussianReal 0 1)).real
      {g : Fin (n + 1) → ℝ | ∀ i : Fin n, σ0 i = decide ((0 ≤ dotProduct g sol.v0) ↔ (0 ≤ dotProduct g (sol.v i)))} *
    ∏ i : Fin n, if σ i = σ0 i then (399 / 500 : ℝ) else 1 - 399 / 500)
