import AFTD.Prelude
import AFTD.Kb.PositiveGeometricQuadraticScalingLimit

/-!
# positive_inverse_quadratic_error_scaling_limit

Topic: analysis   Node: 4d9ce55fa616

Provenance: helper lemma. Inverse-window asymptotics for OP-3076

If a positive real sequence converges to zero, the scaling factor is greater than one, and each backward scaling error is bounded by a nonnegative constant times the square of the next term, then the sequence multiplied by the powers of the scaling factor converges to a strictly positive finite limit.
-/

open Filter
open scoped Topology

theorem positive_inverse_quadratic_error_scaling_limit
    (d : ℕ → ℝ) (lam K : ℝ) (hlam : 1<lam) (hK : 0≤K)
    (hd : ∀ n, 0<d n) (hdlim : Tendsto d atTop (nhds 0))
    (herr : ∀ n, |lam*d (n+1)-d n|≤K*(d (n+1))^2) :
    ∃ z : ℝ, 0<z ∧ Tendsto (fun n : ℕ => lam^n*d n) atTop (nhds z) := by
  let a : ℝ := (lam+1)/2
  have ha : 1<a := by dsimp [a]; linarith
  have ha0 : 0<a := by linarith
  have hlam0 : 0<lam := by linarith
  have hmargin : 0<lam-a := by dsimp [a]; linarith
  have hlim : Tendsto (fun n : ℕ => K*d (n+1)) atTop (nhds 0) := by
    simpa using (hdlim.comp (tendsto_add_atTop_nat 1)).const_mul K
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hmargin))
  let e (n : ℕ) := d (n+N)
  have hepos (n : ℕ) : 0<e n := hd (n+N)
  have hecontract (n : ℕ) : e (n+1) ≤ a⁻¹*e n := by
    have hn : N≤n+N := Nat.le_add_left _ _
    have hs := hN (n+N) hn
    have habs := (abs_le.mp (herr (n+N))).2
    have hmul := mul_le_mul_of_nonneg_right (le_of_lt hs) (le_of_lt (hd (n+N+1)))
    have lower : a*d (n+N+1) ≤ d (n+N) := by nlinarith [habs,hmul]
    dsimp [e]
    have eqn : n+1+N=n+N+1 := by omega
    rw [eqn]
    rw [show a⁻¹*d (n+N)=d (n+N)/a by ring]
    exact (le_div_iff₀ ha0).mpr (by nlinarith)
  have htheta0 : 0≤a⁻¹ := inv_nonneg.mpr ha0.le
  have htheta1 : a⁻¹<1 := inv_lt_one_of_one_lt₀ ha
  have hedec (n : ℕ) : e (n+1) ≤ e n := by
    have p := hecontract n
    have e0 := (hepos n).le
    nlinarith [mul_nonneg (sub_nonneg.mpr htheta1.le) e0]
  have heerr (n : ℕ) : |lam*e (n+1)-e n| ≤ K*(e n)^2 := by
    have orig := herr (n+N)
    have eqn : n+1+N=n+N+1 := by omega
    dsimp [e] at *
    rw [eqn]
    have sq : (d (n+N+1))^2 ≤ (d (n+N))^2 := by
      have hdec := hedec n
      rw [eqn] at hdec
      nlinarith [hd (n+N),hd (n+N+1)]
    exact orig.trans (mul_le_mul_of_nonneg_left sq hK)
  obtain ⟨z,hz,hzlim⟩ := positive_geometric_quadratic_scaling_limit e lam a⁻¹ K hlam0 htheta0 htheta1 hK hepos hecontract heerr
  refine ⟨lam^N*z,mul_pos (pow_pos hlam0 _) hz,?_⟩
  apply (tendsto_add_atTop_iff_nat N).mp
  have h := hzlim.const_mul (lam^N)
  convert h using 1
  ext n
  dsimp [e]
  rw [pow_add]
  ring
