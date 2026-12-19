import AFTD.Prelude

/-!
# truncated_column_diff_five

Topic: combinatorics   Node: c9533d3cce0f

Provenance: formalization of a published result. Source: arXiv:2612.28218 Lemma 7.2

For L = 5, the consecutive coefficient difference c_n - c_{n-1} of the truncated column generating function C_5(x) = ∏_{d=1}^5 (1 - (-1)^{d-1} X^d)⁻¹ is at least -1 for all integers n ≥ 1.
-/

open PowerSeries

noncomputable def truncated_column_diff_five_d5_series : PowerSeries ℚ :=
  (1 + PowerSeries.X ^ 2)⁻¹ * (1 - PowerSeries.X ^ 3)⁻¹ *
  (1 + PowerSeries.X ^ 4)⁻¹ * (1 - PowerSeries.X ^ 5)⁻¹

noncomputable def truncated_column_diff_five_q5_series : PowerSeries ℚ :=
  (1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 5) * (1 - PowerSeries.X ^ 8)

noncomputable def truncated_column_diff_five_c5_series : PowerSeries ℚ :=
  ∏ d ∈ Finset.Icc 1 5,
    (1 - PowerSeries.C ((-1 : ℚ) ^ (d - 1)) * PowerSeries.X ^ d)⁻¹

lemma truncated_column_diff_five_q5_mul_d5 :
    truncated_column_diff_five_q5_series * truncated_column_diff_five_d5_series
      = 1 - (PowerSeries.X : PowerSeries ℚ) ^ 2 := by
  unfold truncated_column_diff_five_q5_series truncated_column_diff_five_d5_series
  let X : PowerSeries ℚ := PowerSeries.X
  have h3 : (1 - X ^ 3) * (1 - X ^ 3)⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    simp [PowerSeries.constantCoeff, X, PowerSeries.X]
  have h5 : (1 - X ^ 5) * (1 - X ^ 5)⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    simp [PowerSeries.constantCoeff, X, PowerSeries.X]
  have h2 : (1 + X ^ 2) * (1 + X ^ 2)⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    simp [PowerSeries.constantCoeff, X, PowerSeries.X]
  have h4 : (1 + X ^ 4) * (1 + X ^ 4)⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    simp [PowerSeries.constantCoeff, X, PowerSeries.X]
  change (1 - X ^ 3) * (1 - X ^ 5) * (1 - X ^ 8) *
        ((1 + X ^ 2)⁻¹ * (1 - X ^ 3)⁻¹ * (1 + X ^ 4)⁻¹ * (1 - X ^ 5)⁻¹)
      = 1 - X ^ 2
  calc
    (1 - X ^ 3) * (1 - X ^ 5) * (1 - X ^ 8) *
        ((1 + X ^ 2)⁻¹ * (1 - X ^ 3)⁻¹ * (1 + X ^ 4)⁻¹ * (1 - X ^ 5)⁻¹)
        = ((1 - X ^ 3) * (1 - X ^ 3)⁻¹) *
          ((1 - X ^ 5) * (1 - X ^ 5)⁻¹) *
          ((1 - X ^ 8) * (1 + X ^ 2)⁻¹ * (1 + X ^ 4)⁻¹) := by ring
    _ = (1 - X ^ 8) * (1 + X ^ 2)⁻¹ * (1 + X ^ 4)⁻¹ := by rw [h3, h5]; ring
    _ = 1 - X ^ 2 := by
      have hpoly : (1 - X ^ 8) = (1 - X ^ 2) * (1 + X ^ 2) * (1 + X ^ 4) := by ring
      rw [hpoly]
      calc
        (1 - X ^ 2) * (1 + X ^ 2) * (1 + X ^ 4) *
              (1 + X ^ 2)⁻¹ * (1 + X ^ 4)⁻¹
            = (1 - X ^ 2) *
                (((1 + X ^ 2) * (1 + X ^ 2)⁻¹) *
                 ((1 + X ^ 4) * (1 + X ^ 4)⁻¹)) := by ring
        _ = 1 - X ^ 2 := by simp [h2, h4]

lemma truncated_column_diff_five_q5_exp :
    truncated_column_diff_five_q5_series =
      (1 : PowerSeries ℚ) - PowerSeries.X ^ 3 - PowerSeries.X ^ 5
        + PowerSeries.X ^ 11 + PowerSeries.X ^ 13 - PowerSeries.X ^ 16 := by
  unfold truncated_column_diff_five_q5_series
  ring

lemma truncated_column_diff_five_coeff_q5_mul (n : ℕ) (F : PowerSeries ℚ) :
    PowerSeries.coeff n (truncated_column_diff_five_q5_series * F) =
      PowerSeries.coeff n F
      - (if 3 ≤ n then PowerSeries.coeff (n - 3) F else 0)
      - (if 5 ≤ n then PowerSeries.coeff (n - 5) F else 0)
      + (if 11 ≤ n then PowerSeries.coeff (n - 11) F else 0)
      + (if 13 ≤ n then PowerSeries.coeff (n - 13) F else 0)
      - (if 16 ≤ n then PowerSeries.coeff (n - 16) F else 0) := by
  rw [truncated_column_diff_five_q5_exp]
  have h : ((1 : PowerSeries ℚ) - PowerSeries.X ^ 3 - PowerSeries.X ^ 5
      + PowerSeries.X ^ 11 + PowerSeries.X ^ 13 - PowerSeries.X ^ 16) * F
      = F - PowerSeries.X ^ 3 * F - PowerSeries.X ^ 5 * F
        + PowerSeries.X ^ 11 * F + PowerSeries.X ^ 13 * F
        - PowerSeries.X ^ 16 * F := by
    ring
  rw [h]
  simp only [map_sub, map_add, PowerSeries.coeff_X_pow_mul']

def truncated_column_diff_five_d5_rhs (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  (if n = 0 then (1 : ℤ) else 0) - (if n = 2 then (1 : ℤ) else 0)
  + (if 3 ≤ n then f (n - 3) else 0)
  + (if 5 ≤ n then f (n - 5) else 0)
  - (if 11 ≤ n then f (n - 11) else 0)
  - (if 13 ≤ n then f (n - 13) else 0)
  + (if 16 ≤ n then f (n - 16) else 0)

def truncated_column_diff_five_d5 : ℕ → ℤ
  | n =>
      (if n = 0 then (1 : ℤ) else 0) - (if n = 2 then (1 : ℤ) else 0)
      + (if h : 3 ≤ n then truncated_column_diff_five_d5 (n - 3) else 0)
      + (if h : 5 ≤ n then truncated_column_diff_five_d5 (n - 5) else 0)
      - (if h : 11 ≤ n then truncated_column_diff_five_d5 (n - 11) else 0)
      - (if h : 13 ≤ n then truncated_column_diff_five_d5 (n - 13) else 0)
      + (if h : 16 ≤ n then truncated_column_diff_five_d5 (n - 16) else 0)
termination_by n => n
decreasing_by all_goals omega

lemma truncated_column_diff_five_d5_eq_rhs (n : ℕ) :
    truncated_column_diff_five_d5 n =
      truncated_column_diff_five_d5_rhs truncated_column_diff_five_d5 n := by
  rw [truncated_column_diff_five_d5]
  rfl

def truncated_column_diff_five_d5_cert : List ℤ :=
  [1, 0, -1, 1, 0, 0, 1, -1, 1, 1, -1, 1, 0, 0, 1, 0, 1,
   0, 0, 1, 0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1,
   1, 1, 0, 1, 1, 1, 1, 0, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 1, 1, 1, 1,
   2, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 2, 2, 0, 2, 2, 1, 2, 1,
   2, 2, 1, 2, 1, 2, 2, 1, 3, 1, 1, 3, 1, 2, 2, 1, 3, 2, 1, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 3,
   2, 1, 3, 2, 2, 3, 1, 3, 3, 1, 3, 2, 2, 3, 2, 3]

def truncated_column_diff_five_d5_cert_get (n : ℕ) : ℤ :=
  truncated_column_diff_five_d5_cert.getD n 0

def truncated_column_diff_five_d5_cert_rec_check : Bool :=
  (List.range 137).all
    (fun n => truncated_column_diff_five_d5_cert_get n ==
      truncated_column_diff_five_d5_rhs truncated_column_diff_five_d5_cert_get n)

def truncated_column_diff_five_d5_cert_bound_check : Bool :=
  (List.range 137).all
    (fun n => decide ((-1 : ℤ) ≤ truncated_column_diff_five_d5_cert_get n))

def truncated_column_diff_five_d5_cert_shift_check : Bool :=
  (List.range 17).all
    (fun n => truncated_column_diff_five_d5_cert_get (n + 120) ==
      truncated_column_diff_five_d5_cert_get n + 2)

lemma truncated_column_diff_five_d5_cert_rec_check_true :
    truncated_column_diff_five_d5_cert_rec_check = true := by decide

lemma truncated_column_diff_five_d5_cert_bound_check_true :
    truncated_column_diff_five_d5_cert_bound_check = true := by decide

lemma truncated_column_diff_five_d5_cert_shift_check_true :
    truncated_column_diff_five_d5_cert_shift_check = true := by decide

lemma truncated_column_diff_five_d5_cert_rec (n : ℕ) (hn : n < 137) :
    truncated_column_diff_five_d5_cert_get n =
      truncated_column_diff_five_d5_rhs truncated_column_diff_five_d5_cert_get n := by
  have h := (List.all_eq_true.mp truncated_column_diff_five_d5_cert_rec_check_true)
    n (List.mem_range.mpr hn)
  simpa [truncated_column_diff_five_d5_cert_rec_check] using h

lemma truncated_column_diff_five_d5_eq_cert (n : ℕ) (hn : n < 137) :
    truncated_column_diff_five_d5 n = truncated_column_diff_five_d5_cert_get n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn0 : n = 0
      · subst n
        have hd0 : truncated_column_diff_five_d5 0 = (1 : ℤ) := by
          rw [truncated_column_diff_five_d5]
          norm_num
        rw [hd0]
        rfl
      · have hd3 : truncated_column_diff_five_d5 (n - 3) =
            truncated_column_diff_five_d5_cert_get (n - 3) :=
          ih (n - 3) (by omega) (by omega)
        have hd5 : truncated_column_diff_five_d5 (n - 5) =
            truncated_column_diff_five_d5_cert_get (n - 5) :=
          ih (n - 5) (by omega) (by omega)
        have hd11 : truncated_column_diff_five_d5 (n - 11) =
            truncated_column_diff_five_d5_cert_get (n - 11) :=
          ih (n - 11) (by omega) (by omega)
        have hd13 : truncated_column_diff_five_d5 (n - 13) =
            truncated_column_diff_five_d5_cert_get (n - 13) :=
          ih (n - 13) (by omega) (by omega)
        have hd16 : truncated_column_diff_five_d5 (n - 16) =
            truncated_column_diff_five_d5_cert_get (n - 16) :=
          ih (n - 16) (by omega) (by omega)
        rw [truncated_column_diff_five_d5_eq_rhs]
        simp only [truncated_column_diff_five_d5_rhs, hd3, hd5, hd11, hd13, hd16]
        exact (truncated_column_diff_five_d5_cert_rec n hn).symm

lemma truncated_column_diff_five_d5_bound_cert (n : ℕ) (hn : n < 137) :
    (-1 : ℤ) ≤ truncated_column_diff_five_d5_cert_get n := by
  have h := (List.all_eq_true.mp truncated_column_diff_five_d5_cert_bound_check_true)
    n (List.mem_range.mpr hn)
  simpa [truncated_column_diff_five_d5_cert_bound_check] using h

lemma truncated_column_diff_five_d5_rec_hom (n : ℕ) (hn : 17 ≤ n) :
    truncated_column_diff_five_d5 n =
      truncated_column_diff_five_d5 (n - 3) +
      truncated_column_diff_five_d5 (n - 5) -
      truncated_column_diff_five_d5 (n - 11) -
      truncated_column_diff_five_d5 (n - 13) +
      truncated_column_diff_five_d5 (n - 16) := by
  rw [truncated_column_diff_five_d5_eq_rhs]
  have h0 : ¬ (n = 0) := by omega
  have h2 : ¬ (n = 2) := by omega
  have h3 : 3 ≤ n := by omega
  have h5 : 5 ≤ n := by omega
  have h11 : 11 ≤ n := by omega
  have h13 : 13 ≤ n := by omega
  have h16 : 16 ≤ n := by omega
  simp only [truncated_column_diff_five_d5_rhs, if_neg h0, if_neg h2,
    if_pos h3, if_pos h5, if_pos h11, if_pos h13, if_pos h16]
  ring

lemma truncated_column_diff_five_d5_shift (n : ℕ) :
    truncated_column_diff_five_d5 (n + 120) = truncated_column_diff_five_d5 n + 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : n < 17
      · have h1 := truncated_column_diff_five_d5_eq_cert (n + 120) (by omega)
        have h2 := truncated_column_diff_five_d5_eq_cert n (by omega)
        rw [h1, h2]
        have hcheck :=
          (List.all_eq_true.mp truncated_column_diff_five_d5_cert_shift_check_true)
            n (List.mem_range.mpr hn)
        simpa [truncated_column_diff_five_d5_cert_shift_check] using hcheck
      · have hn17 : 17 ≤ n := by omega
        have hi3 : truncated_column_diff_five_d5 (n - 3 + 120) =
            truncated_column_diff_five_d5 (n - 3) + 2 := ih (n - 3) (by omega)
        have hi5 : truncated_column_diff_five_d5 (n - 5 + 120) =
            truncated_column_diff_five_d5 (n - 5) + 2 := ih (n - 5) (by omega)
        have hi11 : truncated_column_diff_five_d5 (n - 11 + 120) =
            truncated_column_diff_five_d5 (n - 11) + 2 := ih (n - 11) (by omega)
        have hi13 : truncated_column_diff_five_d5 (n - 13 + 120) =
            truncated_column_diff_five_d5 (n - 13) + 2 := ih (n - 13) (by omega)
        have hi16 : truncated_column_diff_five_d5 (n - 16 + 120) =
            truncated_column_diff_five_d5 (n - 16) + 2 := ih (n - 16) (by omega)
        rw [truncated_column_diff_five_d5_rec_hom (n + 120) (by omega),
          truncated_column_diff_five_d5_rec_hom n hn17]
        have e3 : n + 120 - 3 = n - 3 + 120 := by omega
        have e5 : n + 120 - 5 = n - 5 + 120 := by omega
        have e11 : n + 120 - 11 = n - 11 + 120 := by omega
        have e13 : n + 120 - 13 = n - 13 + 120 := by omega
        have e16 : n + 120 - 16 = n - 16 + 120 := by omega
        rw [e3, e5, e11, e13, e16, hi3, hi5, hi11, hi13, hi16]
        ring

lemma truncated_column_diff_five_d5_bound_all (n : ℕ) :
    (-1 : ℤ) ≤ truncated_column_diff_five_d5 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : n < 120
      · have heq := truncated_column_diff_five_d5_eq_cert n (by omega)
        rw [heq]
        exact truncated_column_diff_five_d5_bound_cert n (by omega)
      · have hge : 120 ≤ n := by omega
        have hs := truncated_column_diff_five_d5_shift (n - 120)
        have harg : n - 120 + 120 = n := by omega
        rw [harg] at hs
        rw [hs]
        have hprev := ih (n - 120) (by omega)
        omega

lemma truncated_column_diff_five_coeff_d5_series_eq_d5 (n : ℕ) :
    PowerSeries.coeff n truncated_column_diff_five_d5_series =
      (truncated_column_diff_five_d5 n : ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn0 : n = 0
      · subst n
        have hQ := congrArg (PowerSeries.coeff 0) truncated_column_diff_five_q5_mul_d5
        rw [truncated_column_diff_five_coeff_q5_mul] at hQ
        simp only [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow] at hQ
        have hc0 : PowerSeries.coeff 0 truncated_column_diff_five_d5_series = 1 := by
          simpa using hQ
        have hd0 : truncated_column_diff_five_d5 0 = 1 := by
          rw [truncated_column_diff_five_d5]
          norm_num
        rw [hc0, hd0]
        norm_num
      · have hQ := congrArg (PowerSeries.coeff n) truncated_column_diff_five_q5_mul_d5
        rw [truncated_column_diff_five_coeff_q5_mul] at hQ
        simp only [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow] at hQ
        have hc3 : PowerSeries.coeff (n - 3) truncated_column_diff_five_d5_series =
            (truncated_column_diff_five_d5 (n - 3) : ℚ) := ih (n - 3) (by omega)
        have hc5 : PowerSeries.coeff (n - 5) truncated_column_diff_five_d5_series =
            (truncated_column_diff_five_d5 (n - 5) : ℚ) := ih (n - 5) (by omega)
        have hc11 : PowerSeries.coeff (n - 11) truncated_column_diff_five_d5_series =
            (truncated_column_diff_five_d5 (n - 11) : ℚ) := ih (n - 11) (by omega)
        have hc13 : PowerSeries.coeff (n - 13) truncated_column_diff_five_d5_series =
            (truncated_column_diff_five_d5 (n - 13) : ℚ) := ih (n - 13) (by omega)
        have hc16 : PowerSeries.coeff (n - 16) truncated_column_diff_five_d5_series =
            (truncated_column_diff_five_d5 (n - 16) : ℚ) := ih (n - 16) (by omega)
        simp only [hc3, hc5, hc11, hc13, hc16] at hQ
        have hd : (truncated_column_diff_five_d5 n : ℚ) =
            (if n = 0 then (1 : ℚ) else 0) - (if n = 2 then (1 : ℚ) else 0)
            + (if 3 ≤ n then (truncated_column_diff_five_d5 (n - 3) : ℚ) else 0)
            + (if 5 ≤ n then (truncated_column_diff_five_d5 (n - 5) : ℚ) else 0)
            - (if 11 ≤ n then (truncated_column_diff_five_d5 (n - 11) : ℚ) else 0)
            - (if 13 ≤ n then (truncated_column_diff_five_d5 (n - 13) : ℚ) else 0)
            + (if 16 ≤ n then (truncated_column_diff_five_d5 (n - 16) : ℚ) else 0) := by
          rw [truncated_column_diff_five_d5_eq_rhs]
          simp only [truncated_column_diff_five_d5_rhs]
          push_cast
          ring
        linarith

lemma truncated_column_diff_five_one_sub_mul_c5 :
    (1 - (PowerSeries.X : PowerSeries ℚ)) *
      truncated_column_diff_five_c5_series = truncated_column_diff_five_d5_series := by
  let X : PowerSeries ℚ := PowerSeries.X
  have hprod : truncated_column_diff_five_c5_series =
      (1 - X)⁻¹ * (1 + X ^ 2)⁻¹ * (1 - X ^ 3)⁻¹ *
        (1 + X ^ 4)⁻¹ * (1 - X ^ 5)⁻¹ := by
    unfold truncated_column_diff_five_c5_series
    norm_num [Finset.prod_Icc_succ_top, X]
  have hx : (1 - X) * (1 - X)⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    simp [PowerSeries.constantCoeff, X, PowerSeries.X]
  change (1 - X) * truncated_column_diff_five_c5_series =
    truncated_column_diff_five_d5_series
  rw [hprod]
  calc
    (1 - X) * ((1 - X)⁻¹ * (1 + X ^ 2)⁻¹ * (1 - X ^ 3)⁻¹ *
        (1 + X ^ 4)⁻¹ * (1 - X ^ 5)⁻¹)
      = ((1 - X) * (1 - X)⁻¹) * ((1 + X ^ 2)⁻¹ * (1 - X ^ 3)⁻¹ *
          (1 + X ^ 4)⁻¹ * (1 - X ^ 5)⁻¹) := by ring
    _ = truncated_column_diff_five_d5_series := by rw [hx, one_mul]; rfl

lemma truncated_column_diff_five_coeff_diff_eq (n : ℕ) (hn : 1 ≤ n)
    (F : PowerSeries ℚ) :
    PowerSeries.coeff n F - PowerSeries.coeff (n - 1) F =
      PowerSeries.coeff n ((1 - PowerSeries.X) * F) := by
  have hX : PowerSeries.coeff n (PowerSeries.X * F) =
      PowerSeries.coeff (n - 1) F := by
    have h := PowerSeries.coeff_X_pow_mul' F 1 n
    simpa [hn] using h
  rw [sub_mul, one_mul]
  have hsub : PowerSeries.coeff n (F - PowerSeries.X * F) =
      PowerSeries.coeff n F - PowerSeries.coeff n (PowerSeries.X * F) :=
    (PowerSeries.coeff n).map_sub F (PowerSeries.X * F)
  rw [hsub, hX]

/-- Consecutive coefficient difference lower bound for L = 5. -/
theorem truncated_column_diff_five (n : ℕ) (hn : 1 ≤ n) :
    let C : PowerSeries ℚ := ∏ d ∈ Finset.Icc 1 5, (1 - PowerSeries.C ((-1 : ℚ) ^ (d - 1)) * PowerSeries.X ^ d)⁻¹;
    -1 ≤ PowerSeries.coeff n C - PowerSeries.coeff (n - 1) C := by
  change -1 ≤ PowerSeries.coeff n truncated_column_diff_five_c5_series -
    PowerSeries.coeff (n - 1) truncated_column_diff_five_c5_series
  rw [truncated_column_diff_five_coeff_diff_eq n hn,
    truncated_column_diff_five_one_sub_mul_c5,
    truncated_column_diff_five_coeff_d5_series_eq_d5]
  have h : (-1 : ℚ) ≤ (truncated_column_diff_five_d5 n : ℚ) := by
    exact_mod_cast truncated_column_diff_five_d5_bound_all n
  exact h
