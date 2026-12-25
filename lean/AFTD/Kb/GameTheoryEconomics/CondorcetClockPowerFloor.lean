import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockElapsedFloor
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints

/-!
# condorcet_clock_power_floor

Topic: social_choice   Node: 7a07a8ef70bf

Provenance: helper lemma. OP-4157, IN-2719. See state/campaigns/condorcet_four_tools/clock_joint.md. Experiment 77492 tests the simultaneous polygon with this power floor.

Let r be the nonnegative thirty-second root of one minus the step size h. For a survival sequence starting at one, staying below one and dropping by at most h times the quadratic ceiling, the displayed rational function at the nth power of r to the forty-first bounds survival from below.
-/

open Finset

noncomputable def condorcet_clock_power_floor_D (k : ℝ) : ℝ :=
  999 / 1000 - 461 / 1000 * k

noncomputable def condorcet_clock_power_floor_F (k : ℝ) : ℝ :=
  58 / 100 + (21 / 50) * (269 / 500) * k / condorcet_clock_power_floor_D k

theorem condorcet_clock_power_floor_r_ge (h r : ℝ) (hp : 0 < h) (hs : 1000000000000 * h ≤ 1)
    (rp : 0 ≤ r) (rt : r^32 = 1 - h) : 1 - h ≤ r := by
  have h1 : 0 ≤ 1 - h := by linarith
  have h2 : 1 - h ≤ 1 := by linarith
  have h3 : (1 - h)^32 ≤ 1 - h := by
    have := pow_le_pow_of_le_one h1 h2 (by omega : 1 ≤ 32)
    rwa [pow_one] at this
  have h4 : (1 - h)^32 ≤ r^32 := by rwa [rt]
  have hn : (32 : ℕ) ≠ 0 := by decide
  exact (pow_le_pow_iff_left₀ h1 rp hn).mp h4

theorem condorcet_clock_power_floor_r_le_one (h r : ℝ) (hp : 0 < h)
    (rp : 0 ≤ r) (rt : r^32 = 1 - h) : r ≤ 1 := by
  have h1 : (0 : ℝ) ≤ 1 := by norm_num
  have h2 : r^32 ≤ (1 : ℝ)^32 := by
    rw [rt, one_pow]
    linarith
  have hn : (32 : ℕ) ≠ 0 := by decide
  exact (pow_le_pow_iff_left₀ rp h1 hn).mp h2

theorem condorcet_clock_power_floor_geom32 (r : ℝ) (rp : 0 ≤ r) (r1 : r ≤ 1) :
    1 - r^32 ≤ 32 * (1 - r) := by
  have id : 1 - r^32 = (∑ i ∈ range 32, r^i) * (1 - r) := by
    rw [← geom_sum_mul_of_le_one r1 32]
  rw [id]
  have hs : ∑ i ∈ range 32, r^i ≤ 32 := by
    have h_le : ∀ i ∈ range 32, r^i ≤ 1 := fun i _ => pow_le_one₀ rp r1
    have h_sum := sum_le_card_nsmul (range 32) (fun i => r^i) 1 h_le
    simpa using h_sum
  have : 0 ≤ 1 - r := by linarith
  nlinarith

theorem condorcet_clock_power_floor_geom41_ge (r : ℝ) (rp : 0 ≤ r) (r1 : r ≤ 1) :
    41 * (1 - r) * r^40 ≤ 1 - r^41 := by
  have id : 1 - r^41 = (∑ i ∈ range 41, r^i) * (1 - r) := by
    rw [← geom_sum_mul_of_le_one r1 41]
  rw [id]
  have hs : 41 * r^40 ≤ ∑ i ∈ range 41, r^i := by
    have h_ge : ∀ i ∈ range 41, r^40 ≤ r^i := by
      intro i hi
      have hi' : i ≤ 40 := Nat.le_of_lt_add_one (mem_range.mp hi)
      exact pow_le_pow_of_le_one rp r1 hi'
    have h_sum := card_nsmul_le_sum (range 41) (fun i => r^i) (r^40) h_ge
    simpa using h_sum
  have : 0 ≤ 1 - r := by linarith
  nlinarith

theorem condorcet_clock_power_floor_geom41_le (r : ℝ) (rp : 0 ≤ r) (r1 : r ≤ 1) :
    1 - r^41 ≤ 41 * (1 - r) := by
  have id : 1 - r^41 = (∑ i ∈ range 41, r^i) * (1 - r) := by
    rw [← geom_sum_mul_of_le_one r1 41]
  rw [id]
  have hs : ∑ i ∈ range 41, r^i ≤ 41 := by
    have h_le : ∀ i ∈ range 41, r^i ≤ 1 := fun i _ => pow_le_one₀ rp r1
    have h_sum := sum_le_card_nsmul (range 41) (fun i => r^i) 1 h_le
    simpa using h_sum
  have : 0 ≤ 1 - r := by linarith
  nlinarith

theorem condorcet_clock_power_floor_bernoulli (h : ℝ) (h1 : h ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * h ≤ (1 - h)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have h_nonneg : 0 ≤ 1 - h := by linarith
    calc 1 - ((n + 1 : ℕ) : ℝ) * h = (1 - (n : ℝ) * h - h) := by push_cast; ring
    _ ≤ (1 - (n : ℝ) * h) * (1 - h) := by
      have : 0 ≤ (n : ℝ) * h^2 := by positivity
      linarith
    _ ≤ (1 - h)^n * (1 - h) := mul_le_mul_of_nonneg_right ih h_nonneg

theorem condorcet_clock_power_floor_u_ge (h r u : ℝ) (hp : 0 < h) (hs : 1000000000000 * h ≤ 1)
    (r1 : r ≤ 1)
    (h32 : 1 - r^32 ≤ 32 * (1 - r))
    (rt : r^32 = 1 - h)
    (u_def : u = r^41)
    (u_ge : 41 * (1 - r) * r^40 ≤ 1 - r^41)
    (r_pow40 : 1 - 40 * h ≤ r^40) :
    (269 / 500 + 1 / 20000 : ℝ) * h ≤ (21 / 50) * (1 - u) := by
  have h_le_32 : h ≤ 32 * (1 - r) := by linarith
  have hr40 : (9999 / 10000 : ℝ) ≤ r^40 := by
    have : (9999 / 10000 : ℝ) ≤ 1 - 40 * (1 / 1000000000000) := by norm_num
    have : 1 - 40 * (1 / 1000000000000 : ℝ) ≤ 1 - 40 * h := by nlinarith
    linarith
  have h_u_bound : (41 / 32 : ℝ) * h * (9999 / 10000) ≤ 1 - u := by
    rw [u_def]
    have eq1 : (41 / 32 : ℝ) * h * (9999 / 10000) = 41 * (h / 32) * (9999 / 10000) := by ring
    rw [eq1]
    have s1 : 41 * (h / 32) * (9999 / 10000) ≤ 41 * (1 - r) * (9999 / 10000) := by nlinarith
    have s2 : 41 * (1 - r) * (9999 / 10000) ≤ 41 * (1 - r) * r^40 := by nlinarith
    exact s1.trans (s2.trans u_ge)
  have step1 : (269 / 500 + 1 / 20000 : ℝ) * h ≤ (21 / 50) * ((41 / 32) * h * (9999 / 10000)) := by
    have : (269 / 500 + 1 / 20000 : ℝ) ≤ (21 / 50) * (41 / 32) * (9999 / 10000) := by norm_num
    nlinarith
  have step2 : (21 / 50 : ℝ) * ((41 / 32) * h * (9999 / 10000)) ≤ (21 / 50) * (1 - u) := by nlinarith
  exact step1.trans step2

theorem condorcet_clock_power_floor_key_algebra (D_k D_ku h u : ℝ)
    (hp : 0 ≤ h)
    (h_bound : 1000000000000 * h ≤ 1)
    (D_ge : 269 / 500 ≤ D_k)
    (D_diff : D_ku ≤ D_k + 41 * h)
    (u_ge : (269 / 500 + 1 / 20000) * h ≤ (21 / 50) * (1 - u)) :
    (269 / 500) * h * D_ku ≤ (21 / 50) * (1 - u) * D_k := by
  have h_small : 41 * (269 / 500) * h ≤ 1 / 20000 * (269 / 500) := by
    calc 41 * (269 / 500 : ℝ) * h ≤ 41 * (269 / 500) * (1 / 1000000000000) := by nlinarith
    _ ≤ 1 / 20000 * (269 / 500) := by norm_num
  have h_D : (269 / 500 : ℝ) * h * D_ku ≤ (269 / 500) * h * (D_k + 41 * h) := by nlinarith
  have h_gap : 41 * (269 / 500 : ℝ) * h^2 ≤ (1 / 20000) * h * D_k := by
    calc 41 * (269 / 500 : ℝ) * h^2 = (41 * (269 / 500) * h) * h := by ring
    _ ≤ (1 / 20000 * (269 / 500)) * h := by nlinarith
    _ = (1 / 20000) * h * (269 / 500) := by ring
    _ ≤ (1 / 20000) * h * D_k := by nlinarith
  have h_rhs : ((269 / 500 : ℝ) + 1 / 20000) * h * D_k ≤ (21 / 50) * (1 - u) * D_k := by nlinarith
  linarith

theorem condorcet_clock_power_floor_step (k u h : ℝ)
    (k0 : 0 ≤ k) (k1 : k ≤ 1) (u1 : u ≤ 1)
    (hk_ineq : (269 / 500) * h * condorcet_clock_power_floor_D (k * u) ≤
      (21 / 50) * (1 - u) * condorcet_clock_power_floor_D k) :
    condorcet_clock_power_floor_F (k * u) ≤
      condorcet_clock_power_floor_F k - h * ClockEcho.cap (1 - condorcet_clock_power_floor_F k) := by
  have hd_k : 269 / 500 ≤ condorcet_clock_power_floor_D k := by
    unfold condorcet_clock_power_floor_D; linarith
  have hd_ku : 269 / 500 ≤ condorcet_clock_power_floor_D (k * u) := by
    unfold condorcet_clock_power_floor_D
    have : k * u ≤ 1 := by nlinarith
    linarith
  have h1 : condorcet_clock_power_floor_D k ≠ 0 := by linarith
  have h2 : condorcet_clock_power_floor_D (k * u) ≠ 0 := by linarith
  have hd2 : (condorcet_clock_power_floor_D k)^2 ≠ 0 := pow_ne_zero 2 h1
  have hd3 : (condorcet_clock_power_floor_D k)^2 * condorcet_clock_power_floor_D (k * u) ≠ 0 :=
    mul_ne_zero hd2 h2
  have h_cap : ClockEcho.cap (1 - condorcet_clock_power_floor_F k) =
      (999 / 1000) * (269 / 500)^2 * k / (condorcet_clock_power_floor_D k)^2 := by
    have hd_lin : 999 - k * 461 ≠ 0 := by
      unfold condorcet_clock_power_floor_D at h1; linarith
    have hd_lin2 : (999 - k * 461)^2 ≠ 0 := pow_ne_zero 2 hd_lin
    unfold ClockEcho.cap condorcet_clock_power_floor_F condorcet_clock_power_floor_D ClockQuad.H
    field_simp; ring
  have h_diff : condorcet_clock_power_floor_F k - condorcet_clock_power_floor_F (k * u) =
      (21 / 50) * (999 / 1000) * (269 / 500) * k * (1 - u) /
        (condorcet_clock_power_floor_D k * condorcet_clock_power_floor_D (k * u)) := by
    have e : condorcet_clock_power_floor_F k - condorcet_clock_power_floor_F (k * u) =
        (21 / 50) * (269 / 500) * (k / condorcet_clock_power_floor_D k -
          k * u / condorcet_clock_power_floor_D (k * u)) := by
      unfold condorcet_clock_power_floor_F; ring
    rw [e, div_sub_div k (k * u) h1 h2]
    have e2 : k * condorcet_clock_power_floor_D (k * u) - condorcet_clock_power_floor_D k * (k * u) =
        (999 / 1000) * k * (1 - u) := by
      unfold condorcet_clock_power_floor_D; ring
    rw [e2]; ring
  have h_alg : condorcet_clock_power_floor_F k - condorcet_clock_power_floor_F (k * u) -
      h * ClockEcho.cap (1 - condorcet_clock_power_floor_F k) =
      ((999 / 1000) * (269 / 500) * k /
        ((condorcet_clock_power_floor_D k)^2 * condorcet_clock_power_floor_D (k * u))) *
      ((21 / 50) * (1 - u) * condorcet_clock_power_floor_D k -
        (269 / 500) * h * condorcet_clock_power_floor_D (k * u)) := by
    rw [h_diff, h_cap]
    have hd_prod : condorcet_clock_power_floor_D k * condorcet_clock_power_floor_D (k * u) ≠ 0 :=
      mul_ne_zero h1 h2
    field_simp
  have h_nonneg : 0 ≤ ((999 / 1000) * (269 / 500) * k /
        ((condorcet_clock_power_floor_D k)^2 * condorcet_clock_power_floor_D (k * u))) *
      ((21 / 50) * (1 - u) * condorcet_clock_power_floor_D k -
        (269 / 500) * h * condorcet_clock_power_floor_D (k * u)) := by
    have factor1 : 0 ≤ (999 / 1000) * (269 / 500) * k /
      ((condorcet_clock_power_floor_D k)^2 * condorcet_clock_power_floor_D (k * u)) := by positivity
    have factor2 : 0 ≤ (21 / 50) * (1 - u) * condorcet_clock_power_floor_D k -
      (269 / 500) * h * condorcet_clock_power_floor_D (k * u) := by linarith
    positivity
  linarith

theorem condorcet_clock_power_floor (h r : ℝ) (n : ℕ) (x : ℕ → ℝ)
    (hp : 0 < h) (hs : 1000000000000*h ≤ 1)
    (rp : 0 ≤ r) (rt : r^32 = 1-h) (init : x 0 = 1)
    (up : ∀ j ≤ n, x j ≤ 1)
    (step : ∀ j < n, x j - h*ClockEcho.cap (1-x j) ≤ x (j+1)) :
    let k := (r^41)^n
    58/100 + (21/50)*(269/500)*k/(999/1000-461/1000*k) ≤ x n := by
  intro k
  change condorcet_clock_power_floor_F ((r^41)^n) ≤ x n
  have r_le1 : r ≤ 1 := condorcet_clock_power_floor_r_le_one h r hp rp rt
  have r_ge_h : 1 - h ≤ r := condorcet_clock_power_floor_r_ge h r hp hs rp rt
  have h_32 : 1 - r^32 ≤ 32 * (1 - r) := condorcet_clock_power_floor_geom32 r rp r_le1
  have u_ge : 41 * (1 - r) * r^40 ≤ 1 - r^41 := condorcet_clock_power_floor_geom41_ge r rp r_le1
  have u_le : 1 - r^41 ≤ 41 * (1 - r) := condorcet_clock_power_floor_geom41_le r rp r_le1
  have r_pow40 : 1 - 40 * h ≤ r^40 := by
    have h_le_1 : h ≤ 1 := by linarith
    calc 1 - 40 * h ≤ (1 - h)^40 := condorcet_clock_power_floor_bernoulli h h_le_1 40
    _ ≤ r^40 := by
      have : 0 ≤ 1 - h := by linarith
      exact pow_le_pow_left₀ this r_ge_h 40
  set u := r^41 with hu_def
  have upos : 0 ≤ u := by rw [hu_def]; positivity
  have ule1 : u ≤ 1 := by rw [hu_def]; exact pow_le_one₀ rp r_le1
  have u_ge_step : (269 / 500 + 1 / 20000 : ℝ) * h ≤ (21 / 50) * (1 - u) :=
    condorcet_clock_power_floor_u_ge h r u hp hs r_le1 h_32 rt hu_def u_ge r_pow40
  have u_le_h : 1 - u ≤ 41 * h := by
    calc 1 - u ≤ 41 * (1 - r) := u_le
    _ ≤ 41 * h := by linarith
  have h_nonneg : 0 ≤ h := by linarith
  have step_fn : ∀ k, 0 ≤ k → k ≤ 1 →
      condorcet_clock_power_floor_F (k * u) ≤
        condorcet_clock_power_floor_F k - h * ClockEcho.cap (1 - condorcet_clock_power_floor_F k) := by
    intro k_val hk0 hk1
    have D_diff : condorcet_clock_power_floor_D (k_val * u) ≤
        condorcet_clock_power_floor_D k_val + 41 * h := by
      have id : condorcet_clock_power_floor_D (k_val * u) =
          condorcet_clock_power_floor_D k_val + (461 / 1000) * k_val * (1 - u) := by
        unfold condorcet_clock_power_floor_D; ring
      have h1 : (461 / 1000 : ℝ) * k_val * (1 - u) ≤ 41 * h := by
        have : (461 / 1000 : ℝ) * k_val ≤ 1 := by linarith
        have : 0 ≤ 1 - u := by linarith
        nlinarith
      linarith
    have D_ge : 269 / 500 ≤ condorcet_clock_power_floor_D k_val := by
      unfold condorcet_clock_power_floor_D; linarith
    have ineq := condorcet_clock_power_floor_key_algebra
      (condorcet_clock_power_floor_D k_val) (condorcet_clock_power_floor_D (k_val * u))
      h u h_nonneg hs D_ge D_diff u_ge_step
    exact condorcet_clock_power_floor_step k_val u h hk0 hk1 ule1 ineq
  induction n with
  | zero =>
    rw [pow_zero]
    change condorcet_clock_power_floor_F 1 ≤ x 0
    have : condorcet_clock_power_floor_F 1 = 1 := by
      unfold condorcet_clock_power_floor_F condorcet_clock_power_floor_D
      norm_num
    rw [this, init]
  | succ m ih =>
    have up_m : ∀ j ≤ m, x j ≤ 1 := fun j hj => up j (by omega)
    have step_m : ∀ j < m, x j - h * ClockEcho.cap (1 - x j) ≤ x (j + 1) := fun j hj => step j (by omega)
    have ih_app := ih up_m step_m
    rw [pow_succ]
    have km_pos : 0 ≤ u^m := pow_nonneg upos m
    have km_le1 : u^m ≤ 1 := pow_le_one₀ upos ule1
    have step_k := step_fn (u^m) km_pos km_le1
    have F_ge : 58 / 100 ≤ condorcet_clock_power_floor_F (u^m) := by
      have hd : 269 / 500 ≤ condorcet_clock_power_floor_D (u^m) := by
        unfold condorcet_clock_power_floor_D; linarith
      unfold condorcet_clock_power_floor_F
      have : 0 ≤ (21 / 50) * (269 / 500) * (u^m) / condorcet_clock_power_floor_D (u^m) := by positivity
      linarith
    have upd := ClockEcho.update (condorcet_clock_power_floor_F (u^m)) (x m) h
      F_ge ih_app (up m (by omega)) hp hs
    have step_last := step m (by omega)
    exact step_k.trans (upd.trans step_last)
