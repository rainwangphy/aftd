import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindContentionFinitePoissonCertificate
import AFTD.Kb.Tcs.PriorBlindContentionThreeWiseFiniteGuarantee
import AFTD.Kb.Tcs.PriorBlindUniformContentionValueMonoIndependence
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# prior_blind_contention_first_four_order_plateau

Topic: online_algorithms   Node: 8caf25230be9

Provenance: original. Related work: OP-3053, proposed following arXiv:2612.01408 and arXiv:2406.15876. See also arXiv:2105.11992 for independent activations.

For each integer independence order t from three through six inclusive, as integer capacity k tends to infinity, the square root of k times one minus the prior-blind uniform contention value at t and k converges to one half. The same marginal-only randomized selector must work for every t-wise independent activation law with the given marginals, and only active items up to capacity may be selected.
-/

open Finset Filter Polynomial
open scoped Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

private theorem finite_moment_weights_continuous_correction {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : I → J → ℝ) (L : I → J → ℝ)
    (hL : ∀ l j, (∑ i, L i l * A i j) = if l = j then 1 else 0)
    (w : I → ℝ) (target : ℕ → J → ℝ)
    (hT : ∀ j, Tendsto (fun k => target k j) atTop (𝓝 (∑ i, w i * A i j))) :
    ∃ z : ℕ → I → ℝ, (∀ i, Tendsto (fun k => z k i) atTop (𝓝 (w i))) ∧
      ∀ k j, (∑ i, z k i * A i j) = target k j := by
  classical
  let e k j := target k j - ∑ i, w i * A i j
  have small (j) : Tendsto (fun k => e k j) atTop (𝓝 0) := by
    simpa [e] using (hT j).sub (tendsto_const_nhds (x := ∑ i, w i * A i j))
  refine ⟨fun k i => w i + ∑ l, e k l * L i l, ?_, ?_⟩
  · intro i
    have hz : Tendsto (fun k => ∑ l, e k l * L i l) atTop (𝓝 (∑ l, (0:ℝ) * L i l)) :=
      tendsto_finsetSum _ (fun l _ => (small l).mul_const _)
    simpa using (tendsto_const_nhds (x := w i)).add hz
  · intro k j
    have adjust : (∑ i, (∑ l, e k l * L i l) * A i j) = e k j := by
      simp only [sum_mul, mul_assoc]
      rw [sum_comm]
      simp only [← mul_sum, hL]
      simp [mul_ite]
    simp only [add_mul,sum_add_distrib,adjust,e]
    ring

private theorem distinct_real_power_moment_coordinate_dual {t : ℕ} (a : Fin t → ℝ)
    (ha : Function.Injective a) : ∃ L : Fin t → Fin t → ℝ, ∀ l j : Fin t,
      (∑ i, L i l * a i ^ j.val) = if l = j then 1 else 0 := by
  classical
  let A := Matrix.vandermonde a
  have unit : IsUnit A.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr ha)
  have inv := Matrix.nonsing_inv_mul A unit
  refine ⟨fun i l => A⁻¹ l i, fun l j => ?_⟩
  simpa only [Matrix.mul_apply, Matrix.one_apply, A, Matrix.vandermonde_apply] using
    congrArg (fun M : Matrix (Fin t) (Fin t) ℝ => M l j) inv

private theorem scaled_capacity_rejection_limit (a : ℕ → ℕ) (u : ℝ)
    (ha : Tendsto (fun k : ℕ => ((a k:ℝ)-k) / Real.sqrt (k:ℝ)) atTop (𝓝 u)) :
    Tendsto (fun k : ℕ => Real.sqrt (k:ℝ) *
      (1 - (min k (a k+1):ℕ)/((a k:ℝ)+1))) atTop (𝓝 (max 0 u)) := by
  let s (k : ℕ) := Real.sqrt (k:ℝ)
  let y (k : ℕ) := ((a k:ℝ)-k) / s k + (s k)⁻¹
  have reci : Tendsto (fun k => (s k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have yl : Tendsto y atTop (𝓝 u) := by simpa [y,s] using ha.add reci
  have den : Tendsto (fun k => 1 + y k*(s k)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (yl.mul reci)
  have lim : Tendsto (fun k => max 0 (y k) / (1+y k*(s k)⁻¹)) atTop (𝓝 (max 0 u)) := by
    have num : Tendsto (fun k : ℕ => max 0 (y k)) atTop (𝓝 (max 0 u)) :=
      (tendsto_const_nhds (x := (0:ℝ))).max yl
    have divlim := num.div den (by norm_num : (1:ℝ) ≠ 0)
    change Tendsto (fun k : ℕ => max 0 (y k) / (1+y k*(s k)⁻¹)) atTop (𝓝 (max 0 u / 1)) at divlim
    simpa only [div_one] using divlim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  have K : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have S : 0 < s k := Real.sqrt_pos.2 K
  have sq : (s k)^2 = (k:ℝ) := Real.sq_sqrt K.le
  have dif : y k = ((a k:ℝ)+1-k)/s k := by dsimp [y]; ring
  have dn : 1+y k*(s k)⁻¹ = ((a k:ℝ)+1)/(k:ℝ) := by
    rw [dif, ←sq]
    field_simp <;> ring
  rw [dn,dif]
  by_cases h : k ≤ a k+1
  · have ineq : (k:ℝ) ≤ (a k:ℝ)+1 := by exact_mod_cast h
    rw [max_eq_right (div_nonneg (by linarith) S.le), min_eq_left h]
    change _ = s k * (1 - (k:ℝ)/((a k:ℝ)+1))
    rw [←sq]
    field_simp <;> ring
  · have ineq : (a k:ℝ)+1 ≤ k := by exact_mod_cast (show a k+1 ≤ k by omega)
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) S.le),min_eq_right (by omega)]
    push_cast
    field_simp
    ring

private noncomputable def standardized_poisson_five_moments (x s : ℝ) : Fin 6 → ℝ :=
  ![1,0,x/s^2,x/s^3,(3*x^2+x)/s^4,(10*x^2+x)/s^5]

private theorem five_centered_moments_imply_poisson_binomial_moments {I : Type*} [Fintype I]
    (k : ℕ) (s : ℝ) (hs : 0 < s) (a : I → ℕ) (u w : I → ℝ)
    (ha : ∀ i, (a i:ℝ) = (k:ℝ)+s*u i)
    (hM : ∀ j : Fin 6, (∑ i, w i * u i ^ j.val) = standardized_poisson_five_moments k s j) :
    ∀ j : Fin 6, (∑ i, w i * ((a i).choose j.val : ℝ)) = (k:ℝ)^j.val / j.val.factorial := by
  classical
  let x : ℝ := k
  have H0 := hM (0 : Fin 6)
  have H1 := hM (1 : Fin 6)
  have H2 := hM (2 : Fin 6)
  have H3 := hM (3 : Fin 6)
  have H4 := hM (4 : Fin 6)
  have H5 := hM (5 : Fin 6)
  norm_num [standardized_poisson_five_moments] at H0 H1 H2 H3 H4 H5
  intro j
  simp_rw [Nat.cast_choose_eq_descPochhammer_div, ← mul_div_assoc]
  rw [← sum_div]
  apply congrArg (fun v : ℝ => v / j.val.factorial)
  simp_rw [ha]
  fin_cases j
  · change (∑ i, w i * (descPochhammer ℝ 0).eval (x+s*u i)) = x^0
    calc
      _ = ((1) * s^0) * (∑ i, w i * (u i)^0) := by
        simp only [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        norm_num [descPochhammer_succ_eval, descPochhammer_zero] <;> ring
      _ = _ := by
        simp only [pow_zero, mul_one, pow_one]
        rw [H0] <;> ring
  · change (∑ i, w i * (descPochhammer ℝ 1).eval (x+s*u i)) = x^1
    calc
      _ = ((1*x^1) * s^0) * (∑ i, w i * (u i)^0) + ((1) * s^1) * (∑ i, w i * (u i)^1) := by
        simp only [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        norm_num [descPochhammer_succ_eval, descPochhammer_zero] <;> ring
      _ = _ := by
        simp only [pow_zero, mul_one, pow_one]
        rw [H0, H1] <;> dsimp [x] <;> field_simp <;> ring
  · change (∑ i, w i * (descPochhammer ℝ 2).eval (x+s*u i)) = x^2
    calc
      _ = ((-1*x^1 + 1*x^2) * s^0) * (∑ i, w i * (u i)^0) + ((-1 + 2*x^1) * s^1) * (∑ i, w i * (u i)^1) + ((1) * s^2) * (∑ i, w i * (u i)^2) := by
        simp only [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        norm_num [descPochhammer_succ_eval, descPochhammer_zero] <;> ring
      _ = _ := by
        simp only [pow_zero, mul_one, pow_one]
        rw [H0, H1, H2] <;> dsimp [x] <;> field_simp <;> ring
  · change (∑ i, w i * (descPochhammer ℝ 3).eval (x+s*u i)) = x^3
    calc
      _ = ((2*x^1 + -3*x^2 + 1*x^3) * s^0) * (∑ i, w i * (u i)^0) + ((2 + -6*x^1 + 3*x^2) * s^1) * (∑ i, w i * (u i)^1) + ((-3 + 3*x^1) * s^2) * (∑ i, w i * (u i)^2) + ((1) * s^3) * (∑ i, w i * (u i)^3) := by
        simp only [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        norm_num [descPochhammer_succ_eval, descPochhammer_zero] <;> ring
      _ = _ := by
        simp only [pow_zero, mul_one, pow_one]
        rw [H0, H1, H2, H3] <;> dsimp [x] <;> field_simp <;> ring
  · change (∑ i, w i * (descPochhammer ℝ 4).eval (x+s*u i)) = x^4
    calc
      _ = ((-6*x^1 + 11*x^2 + -6*x^3 + 1*x^4) * s^0) * (∑ i, w i * (u i)^0) + ((-6 + 22*x^1 + -18*x^2 + 4*x^3) * s^1) * (∑ i, w i * (u i)^1) + ((11 + -18*x^1 + 6*x^2) * s^2) * (∑ i, w i * (u i)^2) + ((-6 + 4*x^1) * s^3) * (∑ i, w i * (u i)^3) + ((1) * s^4) * (∑ i, w i * (u i)^4) := by
        simp only [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        norm_num [descPochhammer_succ_eval, descPochhammer_zero] <;> ring
      _ = _ := by
        simp only [pow_zero, mul_one, pow_one]
        rw [H0, H1, H2, H3, H4] <;> dsimp [x] <;> field_simp <;> ring
  · change (∑ i, w i * (descPochhammer ℝ 5).eval (x+s*u i)) = x^5
    calc
      _ = ((24*x^1 + -50*x^2 + 35*x^3 + -10*x^4 + 1*x^5) * s^0) * (∑ i, w i * (u i)^0) + ((24 + -100*x^1 + 105*x^2 + -40*x^3 + 5*x^4) * s^1) * (∑ i, w i * (u i)^1) + ((-50 + 105*x^1 + -60*x^2 + 10*x^3) * s^2) * (∑ i, w i * (u i)^2) + ((35 + -40*x^1 + 10*x^2) * s^3) * (∑ i, w i * (u i)^3) + ((-10 + 5*x^1) * s^4) * (∑ i, w i * (u i)^4) + ((1) * s^5) * (∑ i, w i * (u i)^5) := by
        simp only [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        norm_num [descPochhammer_succ_eval, descPochhammer_zero] <;> ring
      _ = _ := by
        simp only [pow_zero, mul_one, pow_one]
        rw [H0, H1, H2, H3, H4, H5] <;> dsimp [x] <;> field_simp <;> ring

private theorem integer_sqrt_relative_limit :
    Tendsto (fun k : ℕ => (Nat.sqrt k:ℝ)/Real.sqrt (k:ℝ)) atTop (𝓝 1) := by
  let s (k : ℕ) := Real.sqrt (k:ℝ)
  have inv : Tendsto (fun k => (s k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have low : Tendsto (fun k => 1-(s k)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub inv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have K : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
    have S : 0 < s k := Real.sqrt_pos.2 K
    change 1-(s k)⁻¹ ≤ (Nat.sqrt k:ℝ) / s k
    rw [le_div_iff₀ S]
    have h : s k < (Nat.sqrt k:ℝ)+1 := Real.real_sqrt_lt_nat_sqrt_succ
    have cancel : (1-(s k)⁻¹)*s k = s k-1 := by field_simp <;> ring
    rw [cancel]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have K : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
    exact (div_le_one (Real.sqrt_pos.2 K)).2 Real.nat_sqrt_le_real_sqrt

private theorem five_standardized_poisson_moments_normal_limit (j : Fin 6) :
    Tendsto (fun k : ℕ => standardized_poisson_five_moments k (Nat.sqrt k) j)
      atTop (𝓝 ((![1,0,1,0,3,0] : Fin 6 → ℝ) j)) := by
  let m (k : ℕ) : ℝ := Nat.sqrt k
  let s (k : ℕ) := Real.sqrt (k:ℝ)
  have reci : Tendsto (fun k => (s k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have r : Tendsto (fun k => s k / m k) atTop (𝓝 1) := by
    simpa [s, m] using integer_sqrt_relative_limit.inv₀ (by norm_num : (1:ℝ) ≠ 0)
  have q : Tendsto (fun k => (m k)⁻¹) atTop (𝓝 0) := by
    have top : Tendsto (fun k : ℕ => Nat.sqrt k) atTop atTop := by
      apply tendsto_atTop.2
      intro b; filter_upwards [eventually_ge_atTop (b*b)] with k hk
      exact Nat.le_sqrt.2 hk
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp top)
  let v (k : ℕ) := (k:ℝ)/(m k)^2
  have variance : Tendsto v atTop (𝓝 1) := by
    simpa [v, s, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)] using r.pow 2
  have c3 := variance.mul q
  have c4 := ((variance.pow 2).const_mul 3).add (variance.mul (q.pow 2))
  have c5 := (((variance.pow 2).mul q).const_mul 10).add (variance.mul (q.pow 3))
  fin_cases j
  · simpa [standardized_poisson_five_moments] using (tendsto_const_nhds (f := (atTop:Filter ℕ)) (x := (1:ℝ)))
  · simpa [standardized_poisson_five_moments] using (tendsto_const_nhds (f := (atTop:Filter ℕ)) (x := (0:ℝ)))
  · simpa [standardized_poisson_five_moments,v,m] using variance
  · convert c3 using 1 <;> norm_num [standardized_poisson_five_moments, v, m, div_eq_mul_inv, mul_pow] <;>
      first | (funext k; ring) | ring
  · convert c4 using 1 <;> norm_num [standardized_poisson_five_moments, v, m, div_eq_mul_inv, mul_pow] <;>
      first | (funext k; ring) | ring
  · convert c5 using 1 <;> norm_num [standardized_poisson_five_moments, v, m, div_eq_mul_inv, mul_pow] <;>
      first | (funext k; ring) | ring

private theorem prior_blind_contention_six_integer_grid_lower {I : Type*} [Fintype I]
    (d : I → ℤ) (w : I → ℝ) (hw : ∀ i, 0 < w i)
    (mom : ∀ j : Fin 6, (∑ i, w i * (d i : ℝ)^j.val) = (![1,0,1,0,3,0] : Fin 6 → ℝ) j)
    (L : I → Fin 6 → ℝ)
    (dual : ∀ l j : Fin 6, (∑ i, L i l * (d i:ℝ)^j.val) = if l=j then 1 else 0)
    (b : ℝ) (hb : b < ∑ i, w i * max 0 (d i : ℝ)) :
    ∀ᶠ k : ℕ in atTop, b < Real.sqrt (k:ℝ) * (1-prior_blind_uniform_contention_value 6 k) := by
  classical
  let m (k : ℕ) := Nat.sqrt k
  let a (k : ℕ) (i : I) := ((k:ℤ) + (m k:ℤ)*d i).toNat
  let target (k : ℕ) := standardized_poisson_five_moments k (m k)
  obtain ⟨z,zlim,zexact⟩ := finite_moment_weights_continuous_correction
    (fun i (j : Fin 6) => (d i:ℝ)^j.val) L dual w target (fun j => by
      rw [mom]; exact five_standardized_poisson_moments_normal_limit j)
  have casts (i : I) : ∀ᶠ k : ℕ in atTop, (a k i:ℝ) = (k:ℝ)+(m k:ℝ)*(d i:ℝ) := by
    filter_upwards [eventually_ge_atTop ((d i).natAbs*(d i).natAbs)] with k hk
    have ge : (d i).natAbs ≤ m k := Nat.le_sqrt.2 hk
    have sq : m k*m k ≤ k := Nat.sqrt_le k
    have D : -(m k:ℤ) ≤ d i := by omega
    have sq' : (m k:ℤ)*(m k:ℤ) ≤ (k:ℤ) := by exact_mod_cast sq
    have nonneg : 0 ≤ (k:ℤ)+(m k:ℤ)*d i := by
      nlinarith [mul_le_mul_of_nonneg_left D (show 0 ≤ (m k:ℤ) by positivity)]
    exact_mod_cast Int.toNat_of_nonneg nonneg
  have loss (i : I) := scaled_capacity_rejection_limit (fun k => a k i) (d i:ℝ) (by
    have prod := integer_sqrt_relative_limit.mul_const (d i:ℝ)
    apply (show Tendsto (fun k : ℕ => ((m k:ℝ)/Real.sqrt (k:ℝ))*(d i:ℝ)) atTop (𝓝 (d i:ℝ)) by simpa [m] using prod).congr'
    filter_upwards [casts i] with k hk
    rw [hk]; ring)
  let R (k : ℕ) (i : I) : ℝ := (min k (a k i+1):ℕ)/((a k i:ℝ)+1)
  have lim : Tendsto (fun k : ℕ => ∑ i, z k i * (Real.sqrt (k:ℝ)*(1-R k i))) atTop
      (𝓝 (∑ i, w i * max 0 (d i:ℝ))) := tendsto_finsetSum _ (fun i _ => (zlim i).mul (loss i))
  have positive : ∀ᶠ k in atTop, ∀ i, 0 < z k i :=
    eventually_all.2 (fun i => (zlim i).eventually (Ioi_mem_nhds (hw i)))
  filter_upwards [lim.eventually (Ioi_mem_nhds hb), positive, eventually_all.2 casts,
      eventually_ge_atTop 1] with k lb pos eq hk
  have hs : 0 < (m k:ℝ) := by
    have ge : 1 ≤ m k := Nat.le_sqrt.2 (by omega)
    exact_mod_cast (show 0 < m k by omega)
  have factorial := five_centered_moments_imply_poisson_binomial_moments k (m k) hs (a k)
    (fun i => (d i:ℝ)) (z k) eq (zexact k)
  have bound := prior_blind_contention_finite_poisson_certificate k 6 (by omega) (by decide)
    (a k) (z k) pos factorial
  have mass := factorial (0 : Fin 6)
  norm_num at mass
  have agg : (∑ i, z k i * (Real.sqrt (k:ℝ)*(1-R k i))) =
      Real.sqrt (k:ℝ) * (1-∑ i, z k i * R k i) := by
    calc
      _ = ∑ i, Real.sqrt (k:ℝ)*(z k i - z k i * R k i) := by
        apply sum_congr rfl
        intro i _; ring
      _ = _ := by rw [← mul_sum,sum_sub_distrib,mass]
  rw [agg] at lb
  exact lb.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left bound _) (Real.sqrt_nonneg _))

private theorem finite_integer_grid_five_moment_witness (b : ℝ) (hb : b < 1/2) :
    ∃ (d : Fin 7 → ℤ) (w : Fin 7 → ℝ) (L : Fin 7 → Fin 6 → ℝ),
      (∀ i, 0 < w i) ∧
      (∀ j : Fin 6, (∑ i, w i * (d i : ℝ)^j.val) = (![1,0,1,0,3,0] : Fin 6 → ℝ) j) ∧
      (∀ l j : Fin 6, (∑ i, L i l * (d i:ℝ)^j.val) = if l=j then 1 else 0) ∧
      b < ∑ i, w i * max 0 (d i : ℝ) := by
  classical
  obtain ⟨B,hB⟩ := exists_nat_gt (max (2:ℝ) (1/(1/2-b)))
  have B2 : (2:ℝ) < B := (le_max_left ..).trans_lt hB
  have Bn : 2 < B := by exact_mod_cast B2
  let x : ℝ := B
  let y : ℝ := x+1
  have x2 : 2 < x := B2
  have y2 : 2 < y := by dsimp [y]; linarith
  let c (v : ℝ) := 1/v^2
  let u (v : ℝ) := (v^2-3)/(4*(v^2-1))
  let a (v : ℝ) := 1/(2*v^2*(v^2-1))
  let d : Fin 7 → ℤ := ![0,-1,1,-(B:ℤ),B,-((B:ℤ)+1),(B:ℤ)+1]
  let w : Fin 7 → ℝ := ![c x+c y,u x+u y,u x+u y,a x,a x,a y,a y]
  have good (v : ℝ) (hv : 2 < v) : 0 < c v ∧ 0 < u v ∧ 0 < a v := by
    have hv0 : 0 < v := by linarith
    have h1 : 0 < v^2-1 := by nlinarith
    have h3 : 0 < v^2-3 := by nlinarith
    dsimp [c,u,a]; exact ⟨by positivity,by positivity,by positivity⟩
  obtain ⟨cx,ux,ax⟩ := good x x2
  obtain ⟨cy,uy,ay⟩ := good y y2
  have pos (i : Fin 7) : 0 < w i := by
    fin_cases i <;> simp [w] <;> positivity
  have sums (v : ℝ) (hv : 2 < v) :
      (c v + 2*u v + 2*a v = 1/2) ∧
      (2*u v+2*a v*v^2 = 1/2) ∧ (2*u v+2*a v*v^4 = 3/2) := by
    have H : v^2-1 ≠ 0 := by nlinarith
    have V : v ≠ 0 := by linarith
    dsimp [c,u,a]; constructor
    · field_simp; ring
    · constructor <;> field_simp <;> ring
  obtain ⟨x0,xv,xf⟩ := sums x x2
  obtain ⟨y0,yv,yf⟩ := sums y y2
  have moments (j : Fin 6) :
      (∑ i, w i * (d i : ℝ)^j.val) = (![1,0,1,0,3,0] : Fin 6 → ℝ) j := by
    fin_cases j <;> norm_num [Fin.sum_univ_succ,d,w] <;>
      dsimp only [x,y] at x0 xv xf y0 yv yf ⊢ <;>
      first | (solve | ring) | linear_combination x0+y0 | linear_combination xv+yv | linear_combination xf+yf
  let f (i : Fin 6) : ℝ := (d i.castSucc:ℝ)
  have inj : Function.Injective f := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [f,d] at eq <;> linarith)
  obtain ⟨U,hU⟩ := distinct_real_power_moment_coordinate_dual f inj
  let L (i : Fin 7) (l : Fin 6) : ℝ := Fin.lastCases (motive := fun _ => ℝ) 0 (fun h => U h l) i
  have dual (l j : Fin 6) : (∑ i, L i l * (d i:ℝ)^j.val) = if l=j then 1 else 0 := by
    rw [Fin.sum_univ_castSucc]
    have last : L (Fin.last 6) l = 0 := by simp only [L, Fin.lastCases_last]
    rw [last,zero_mul,add_zero]
    simpa [L,f] using hU l j
  refine ⟨d,w,L,pos,moments,dual,?_⟩
  have la : w 2 * max 0 (d 2:ℝ) ≤ ∑ i, w i * max 0 (d i:ℝ) :=
    single_le_sum (fun i _ => mul_nonneg (pos i).le (le_max_left (0:ℝ) (d i:ℝ))) (mem_univ (2:Fin 7))
  apply lt_of_lt_of_le _ la
  have w2 : w (2 : Fin 7) = u x + u y := rfl
  have d2 : d (2 : Fin 7) = 1 := rfl
  rw [w2,d2]
  norm_num
  have gap : 0 < 1/2-b := by linarith
  have big : 1/(1/2-b) < x := (le_max_right ..).trans_lt hB
  have inv : 1/x < 1/2-b := by
    apply (div_lt_iff₀ (by linarith : 0<x)).2
    have := (div_lt_iff₀ gap).1 big
    linarith
  have U (v : ℝ) (hv : 2<v) (h : x≤v) : 1/4-1/(2*x) ≤ u v := by
    have V : 0 < v^2-1 := by nlinarith
    have X : 0 < x := by linarith
    have id : u v = 1/4 - 1/(2*(v^2-1)) := by dsimp [u]; field_simp [V.ne'] <;> ring
    rw [id]
    apply sub_le_sub_left
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [sq_nonneg (v-1)]
  have hx := U x x2 le_rfl
  have hy := U y y2 (by dsimp [y]; linarith)
  have D : 1/(2*x)+1/(2*x) = 1/x := by ring
  linarith

theorem prior_blind_contention_first_four_order_plateau (t : ℕ) (h3 : 3 ≤ t) (h6 : t ≤ 6) :
    Filter.Tendsto (fun k : ℕ => Real.sqrt (k:ℝ) * (1-prior_blind_uniform_contention_value t k))
      Filter.atTop (nhds (1/2 : ℝ)) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨d,w,L,pos,mom,dual,gap⟩ := finite_integer_grid_five_moment_witness b hb
    filter_upwards [prior_blind_contention_six_integer_grid_lower d w pos mom L dual b gap] with k hk
    exact hk.trans_le (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (prior_blind_uniform_contention_value_mono_independence t 6 k h6) _)
      (Real.sqrt_nonneg _))
  · intro c hc
    let s (k : ℕ) := Real.sqrt (k:ℝ)
    have reci : Tendsto (fun k => (s k)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hi : Tendsto (fun k => (1/2:ℝ)+(s k)⁻¹) atTop (𝓝 (1/2)) := by
      simpa using (tendsto_const_nhds (x := (1/2:ℝ))).add reci
    filter_upwards [hi.eventually (Iio_mem_nhds hc),eventually_ge_atTop 1] with k high hk
    apply lt_of_le_of_lt _ high
    have K : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
    have S : 0 < s k := Real.sqrt_pos.2 K
    have sq : (s k)^2 = (k:ℝ) := Real.sq_sqrt K.le
    have est := prior_blind_contention_three_wise_finite_guarantee t k h3 hk
    have loss : s k*(1-prior_blind_uniform_contention_value t k) ≤ s k*((s k/2+1)/(k:ℝ)) :=
      mul_le_mul_of_nonneg_left (by dsimp [s]; linarith) S.le
    apply loss.trans
    rw [← sq]; field_simp; nlinarith
