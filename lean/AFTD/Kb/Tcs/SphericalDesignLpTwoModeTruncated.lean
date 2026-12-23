import AFTD.Prelude
import AFTD.Kb.Tcs.Op4252TwoModeParameters
import AFTD.Kb.Tcs.SphericalDesignLpTwoModeSignTest
import AFTD.Kb.Tcs.SphericalDesignLpValues
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Op4252MonicZonalProducts

/-!
# spherical_design_lp_two_mode_truncated

Topic: combinatorics   Node: e9ff7f5546c9

Provenance: original. Related work: OP-4252, IN-2617. Below the threshold of Hexagon 2612.00434v1, Theorem 1. The scaling here has strength divided by dimension tending to zero, outside the positive limiting ratio in arXiv:2612.00830.

Let n,d be natural numbers with n≥4, n²≤2d and d≤n²−2. Then there exist real coefficients f indexed by natural numbers, a real α>0 and weights w_i≥0 and real nodes x_i indexed by Fin(n+1). Write F for spherical_zonal_series d (2n+4) f. We have f_0=1, f_k≥0 for 1≤k≤2n, f_(2n+1)=f_(2n+2)=0, f_(2n+3)<0, f_(2n+4)<0 and F(z)≥0 for |z|≤1. Every i with w_i≠0 satisfies |x_i|<1 and F(x_i)=0. Also αF(1)=1. The moments m_k=α+∑_i w_i spherical_zonal_term d k (x_i) satisfy m_0=1, m_k=0 for 1≤k≤2n, m_(2n+1)>0, m_(2n+2)>0, m_(2n+3)=m_(2n+4)=0. F(1) is maximal through degree 2n+4. For every natural j≤2n+4 and real coefficient sequence g with g_0=1, g_k≤0 for 2n<k≤j and G=spherical_zonal_series d j g nonnegative on the interval [−1,1], we have G(1)≤F(1). If m_k≥0 for every k>2n+4 then F(1) is the greatest element of spherical_design_lp_values d (2n).
-/

open Finset
set_option maxHeartbeats 1000000

theorem spherical_design_lp_two_mode_truncated (n d : ℕ) (hn : 4 ≤ n) (hb : n^2 ≤ 2*d) (hu : d ≤ n^2-2) :
    ∃ (f : ℕ → ℝ) (α : ℝ) (w x : Fin (n+1) → ℝ),
      0 < α ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≠ 0 → |x i| < 1) ∧
      f 0 = 1 ∧ (∀ k, 1 ≤ k → k ≤ 2*n → 0 ≤ f k) ∧
      f (2*n+1) = 0 ∧ f (2*n+2) = 0 ∧ f (2*n+3) < 0 ∧ f (2*n+4) < 0 ∧
      (∀ z, |z| ≤ 1 → 0 ≤ spherical_zonal_series d (2*n+4) f z) ∧
      (∀ i, w i ≠ 0 → spherical_zonal_series d (2*n+4) f (x i) = 0) ∧
      α*spherical_zonal_series d (2*n+4) f 1 = 1 ∧
      let m := fun k => α+∑ i, w i*spherical_zonal_term d k (x i)
      m 0=1 ∧ (∀ k, 1 ≤ k → k ≤ 2*n → m k=0) ∧
      0 < m (2*n+1) ∧ 0 < m (2*n+2) ∧ m (2*n+3)=0 ∧ m (2*n+4)=0 ∧
      (∀ j, j ≤ 2*n+4 → ∀ g : ℕ → ℝ, g 0 = 1 →
        (∀ k, 2*n < k → k ≤ j → g k ≤ 0) →
        (∀ z, |z| ≤ 1 → 0 ≤ spherical_zonal_series d j g z) →
        spherical_zonal_series d j g 1 ≤ spherical_zonal_series d (2*n+4) f 1) ∧
      ((∀ k, 2*n+4 < k → 0 ≤ m k) →
        IsGreatest (spherical_design_lp_values d (2*n)) (spherical_zonal_series d (2*n+4) f 1)) := by
  have hd : 8 ≤ d := by nlinarith
  obtain ⟨p,t,r,pp,pa,tp,tu,tb,rp,_,_,qp,first,second,eq,ep,up,gp⟩ :=
    op4252_two_mode_parameters hd hn hb hu
  exact spherical_design_lp_two_mode_sign_test n d hn (by omega) p t r pp pa tp tu tb rp
    qp first second eq ep up gp
