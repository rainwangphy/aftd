import AFTD.Prelude

/-!
# ks2_paper_gap_parameters

Topic: np_completeness   Node: e15f6d2c2f0e

Provenance: helper lemma. arXiv:2611.27740, Theorem 3.1, asymptotics of the explicit soundness parameter.

For every strictly positive real c less than one, there is an even integer r at least four such that c times the square root of 1/(r+2) is strictly below the published soundness gap sqrt(r-4r/(r-1)^2)/(r+2).
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
def ks2_paper_alpha (r : ℕ) : ℚ := 1 / ((r:ℚ)+2)

noncomputable def ks2_paper_beta (r : ℕ) : ℝ :=
  Real.sqrt ((r:ℝ) - 4*(r:ℝ)/((r:ℝ)-1)^2) / ((r:ℝ)+2)

theorem ks2_paper_gap_parameters (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    ∃ r : ℕ, Even r ∧ 4 ≤ r ∧ c * Real.sqrt (ks2_paper_alpha r : ℝ) < ks2_paper_beta r := by
  have hδ : 0 < 1-c^2 := by nlinarith [mul_pos (sub_pos.mpr hc1) (show 0 < 1+c by positivity)]
  obtain ⟨k,hk⟩ := exists_nat_gt (4/(1-c^2))
  let r := 2*(k+2)
  have h4 : 4 ≤ r := by dsimp [r]; omega
  have hr : (4:ℝ) ≤ r := by exact_mod_cast h4
  have hkr : (k:ℝ) ≤ r := by exact_mod_cast (show k ≤ r by dsimp [r]; omega)
  have hm : (4:ℝ) < ((r:ℝ)+2)*(1-c^2) := by
    have hh := (div_lt_iff₀ hδ).mp hk
    nlinarith [mul_le_mul_of_nonneg_right hkr hδ.le]
  have hd : 0 < ((r:ℝ)-1)^2 := sq_pos_of_pos (by linarith)
  have hsub : 4*(r:ℝ)/((r:ℝ)-1)^2 ≤ 2 := by
    apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg (show (0:ℝ) ≤ (r:ℝ)-4 by linarith) (show (0:ℝ) ≤ r by positivity)]
  have hpos : 0 ≤ (r:ℝ) - 4*(r:ℝ)/((r:ℝ)-1)^2 := by linarith
  have hden : 0 < (r:ℝ)+2 := by positivity
  have ha : (ks2_paper_alpha r : ℝ) = 1 / ((r:ℝ)+2) := by simp [ks2_paper_alpha]
  refine ⟨r,⟨k+2,by dsimp [r]; omega⟩,h4,?_⟩
  rw [ks2_paper_beta,ha]
  apply (lt_div_iff₀ hden).2
  apply (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hpos]
  have hcan : (1/((r:ℝ)+2))*((r:ℝ)+2)^2 = (r:ℝ)+2 := by field_simp
  rw [mul_assoc,hcan]
  nlinarith
