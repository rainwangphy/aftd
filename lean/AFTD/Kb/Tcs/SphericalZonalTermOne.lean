import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spherical_zonal_term_one

Topic: combinatorics   Node: 8b56481da570

Provenance: helper lemma. step towards constant_distance_potential_linear_programming_bound

In dimension d ≥ 2 every normalized zonal mode takes the value 1 at z = 1, and the mode of degree 0 is identically 1.
-/

open Finset Polynomial
namespace DualSweep
theorem pos_choose (m : ℕ) (b : ℝ) (hb : -1 < b) : 0 < Ring.choose (m+b) m := by
  have aux (n : ℕ) (h : n ≤ m) : 0 < Ring.choose (m+b) n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have ch (y : ℝ) (r : ℕ) :
          Ring.choose y (r+1) * ((r:ℝ)+1) = Ring.choose y r * (y-r) := by
        rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right, smeval_mul]
        simp [smeval_sub, smeval_X, smeval_natCast, Nat.factorial_succ]
        field_simp
      have h' : (n:ℝ)+1 ≤ m := by exact_mod_cast h
      apply pos_of_mul_pos_left _ (by positivity : 0 ≤ (n:ℝ)+1)
      rw [ch]
      exact mul_pos (ih (by omega)) (by linarith)
  exact aux m le_rfl
lemma upper (m : ℕ) (a c : ℝ) (ha : -1<a) : 0 < (shifted_jacobi_polynomial m a c).eval 1 := by
  unfold shifted_jacobi_polynomial
  rw [eval_finsetSum,sum_eq_single 0]
  · simpa using pos_choose m a ha
  · intro i _ ne
    simp [zero_pow ne]
  simp

end DualSweep

/-- Normalization value and the degree-zero mode. -/
theorem spherical_zonal_term_one (d k : ℕ) (hd : 2 ≤ d) :
    spherical_zonal_term d k 1 = 1 ∧ spherical_zonal_term d 0 = fun _ => 1 := by
  have r : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h := DualSweep.upper k (((d:ℝ)-3)/2) (((d:ℝ)-3)/2) (by linarith)
  constructor
  · unfold spherical_zonal_term
    dsimp only
    rw [show ((1:ℝ)+1)/2=1 by norm_num,div_self h.ne']
  · funext z
    simp [spherical_zonal_term,shifted_jacobi_polynomial]
