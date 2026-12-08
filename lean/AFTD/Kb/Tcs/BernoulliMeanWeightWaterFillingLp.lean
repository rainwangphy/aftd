import AFTD.Prelude
import AFTD.Kb.Tcs.BernoulliJobExpectation
import AFTD.Kb.Tcs.WaterFillingG

/-!
# bernoulli_mean_weight_water_filling_lp

Topic: approximation   Node: 6f5ac55b75f4

Provenance: formalization of a published result. Source: von Aspern, Schulz and Vairo, arXiv:2611.30731 (2026), Theorem 3 and equations (8)–(9). https://arxiv.org/html/2611.30731v1 The Bernoulli formulas specialize the expectation to independent two-point processing times.

The infimum of the sum of q b_j C_j over real completion vectors C subject to one inequality for each job subset S. The sum of q b_j C_j over S must be at least one half of the sum of q(2q−1) times the squared lengths b_j² over S plus the bernoulli_job_expectation of the water-filling energy of the realized vector masked to S. For a success probability q and positive sizes b these are exactly the variance-corrected water-filling constraints with job weights equal to their means.
-/

noncomputable def bernoulli_mean_weight_water_filling_lp (m n : ℕ) (q : ℝ) (b : Fin n → ℝ) : ℝ :=
  sInf {z : ℝ | ∃ C : Fin n → ℝ, (∀ S : Finset (Fin n),
    ((q * (2*q-1)) * (∑ j ∈ S, (b j)^2) +
      bernoulli_job_expectation q b (fun p => water_filling_g m (fun j => if j ∈ S then p j else 0))) / 2 ≤
       ∑ j ∈ S, (q * b j) * C j) ∧ z = ∑ j : Fin n, (q * b j) * C j}
