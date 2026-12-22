import AFTD.Prelude

/-!
# op4040_physical_pair_cost

Topic: combinatorics   Node: c4f460855357

Provenance: helper lemma. OP-4040. IN-2560. Mixed radial midpoint construction for constant distance sums related to arXiv:2612.17520 and arXiv:2612.00830.

For positive radii r,s suppose A+B is nonnegative and A is bounded above by cosh of p times the difference of absolute logarithms, strictly when the absolute logarithms differ. Then the arithmetic mean of the squared p-th powers plus B times the product of p-th powers is nonnegative and vanishes only at equal radii.
-/

set_option maxHeartbeats 2000000
open Real

theorem op4040_physical_pair_cost (p : ℕ) (hp : 2 ≤ p) (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (A B : ℝ) (hab : 0 ≤ A+B)
    (hle : A ≤ Real.cosh (p*(|Real.log s|-|Real.log r|)))
    (hlt : |Real.log r| ≠ |Real.log s| → A < Real.cosh (p*(|Real.log s|-|Real.log r|))) :
    let E := ((r^p)^2+(s^p)^2)/2+r^p*s^p*B
    0 ≤ E ∧ (E = 0 → r=s) := by
  intro E
  let C := cosh (p*(log s-log r))
  have h : cosh (p*(|log s|-|log r|)) ≤ C := by
    unfold C
    rw [←cosh_abs (p*(|log s|-|log r|)),←cosh_abs (p*(log s-log r))]
    apply cosh_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (abs_nonneg _)) (Set.mem_Ici.mpr (abs_nonneg _))
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le _ _) (abs_nonneg _)
  have e : E = r^p*s^p*(C+B) := by
    have rr := exp_log hr
    have ss := exp_log hs
    unfold C E
    rw [cosh_eq,mul_sub,neg_sub,exp_sub,exp_sub,exp_nat_mul,exp_nat_mul,rr,ss]
    field_simp
    ring
  rw [e]
  refine ⟨mul_nonneg (by positivity) (by linarith),fun he => ?_⟩
  have ne := (mul_eq_zero.mp he).resolve_left (by positivity)
  have z : |log r| = |log s| := by
    by_contra bad
    linarith only [ne,h,hab,hlt bad]
  rw [z,sub_self,mul_zero,cosh_zero] at hle
  by_contra bad
  have pl : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have sl : log s ≠ log r := fun t => bad (by rw [←exp_log hr,←exp_log hs,t])
  have nz : 0 < |(p:ℝ)*(log s-log r)| := abs_pos.mpr (mul_ne_zero pl.ne' (sub_ne_zero.mpr sl))
  have gap := cosh_strictMonoOn (Set.mem_Ici.mpr le_rfl) nz.le nz
  rw [cosh_zero,cosh_abs] at gap
  unfold C at ne
  linarith only [gap,ne,hle,hab]
