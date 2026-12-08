import AFTD.Prelude
import AFTD.Kb.Tcs.WaterFillingG

/-!
# exponential_water_filling_lp_opt

Topic: approximation   Node: 56f004d1ca27

Provenance: formalization of a published result. Source: von Aspern, Schulz and Vairo, arXiv:2611.30731, §§4.2–4.3, LP (8) and Lemma 4. https://arxiv.org/html/2611.30731v1

For independent exponential processing times of positive rates r_j and weights w_j, the stochastic water-filling LP optimum is the infimum of the sum of w_j C_j over real completion vectors C. For each job subset S, the sum over S of C_j/r_j must be at least half the expectation of water_filling_g on the vector of realized lengths restricted to S and zero elsewhere. The expectation uses the product of exponential measures.
-/

noncomputable def exponential_water_filling_lp_opt (m n : ℕ) (r w : Fin n → ℝ) : ℝ :=
  let law := MeasureTheory.Measure.pi (fun j => ProbabilityTheory.expMeasure (r j))
  sInf {cost : ℝ | ∃ C : Fin n → ℝ,
    (∀ S : Finset (Fin n), (1/2 : ℝ) * MeasureTheory.integral law
      (fun p : Fin n → ℝ => water_filling_g m (fun j => if j ∈ S then p j else 0)) ≤
      ∑ j ∈ S, (r j)⁻¹ * C j) ∧ cost = ∑ j : Fin n, w j * C j}
