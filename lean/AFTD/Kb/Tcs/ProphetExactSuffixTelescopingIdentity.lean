import AFTD.Prelude
import AFTD.Kb.Tcs.ProphetTelescopingWeightsSum
import AFTD.Kb.Tcs.ProphetTelescopingTermFactorization
import AFTD.Kb.Tcs.ProphetTelescopingWeightInteriorCancel
import AFTD.Kb.Tcs.ProphetTelescopingWeightBoundaryN
import AFTD.Kb.Tcs.ProphetTelescopingWeightBoundaryK

/-!
# prophet_exact_suffix_telescoping_identity

Topic: online_algorithms   Node: 18207a36be05

Provenance: formalization of a published result. Source: arXiv:2612.41760 Lemma 2.2

Exact suffix telescoping identity for bounded-cost prophet inequality (arXiv:2612.41760, Lemma 2.2): for natural numbers n and k satisfying 2 ≤ n and k + 2 ≤ n, and any sequence x : ℕ → ℝ satisfying x(j + 1) < x(j) for all j < n and 0 < x(j) for all j ≤ n: let r = 1 - 1/n in ℝ, β : ℕ → ℝ defined by β(j) = (1/n) * r^(n - j), T : ℕ → ℝ defined by T(j) = (x(j) - x(j + 1))^n / (x(j - 1) - x(j))^(n - 1) for j < n and T(n) = x(n)^n / x(n - 1)^(n - 1), and ratio : ℕ → ℝ defined by ratio(j) = x(j) / x(j - 1). Then the weights satisfy r^(n - k) + ∑ j ∈ Finset.Icc (k + 1) n, β(j) = 1, and the suffix product satisfies ∏ j ∈ Finset.Icc (k + 1) n, (T(j))^(β(j)) = ((1 - ratio(n))^r / (1 - ratio(k + 1))^(r^(n - k))) * (x(n) / (x(k))^(r^(n - k))).
-/

open Finset

lemma prophet_exact_suffix_telescoping_identity_term_eval (n : ℕ) (hn : 2 ≤ n) (j : ℕ)
    (y : ℕ → ℝ) (hy : ∀ i, 0 < y i) (β : ℕ → ℝ) :
    (y j ^ n / y (j - 1) ^ (n - 1)) ^ β j =
      y j ^ ((n : ℝ) * β j) / y (j - 1) ^ (((n : ℝ) - 1) * β j) := by
  have hyj_pos : 0 < y j := hy j
  have hyjm1_pos : 0 < y (j - 1) := hy (j - 1)
  have hyj_pow_pos : 0 < y j ^ n := pow_pos hyj_pos n
  have hyjm1_pow_pos : 0 < y (j - 1) ^ (n - 1) := pow_pos hyjm1_pos (n - 1)
  rw [Real.div_rpow (le_of_lt hyj_pow_pos) (le_of_lt hyjm1_pow_pos)]
  have h1 : (y j ^ n) ^ β j = y j ^ ((n : ℝ) * β j) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hyj_pos)]
  have h2 : (y (j - 1) ^ (n - 1)) ^ β j = y (j - 1) ^ (((n : ℝ) - 1) * β j) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hyjm1_pos)]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have : 1 ≤ n := by omega
      rw [Nat.cast_sub this, Nat.cast_one]
    rw [hcast]
  rw [h1, h2]

lemma prophet_exact_suffix_telescoping_identity_step
    (n : ℕ) (hn : 2 ≤ n)
    (a m : ℕ) (ham : a + m < n)
    (y : ℕ → ℝ) (hy : ∀ j, 0 < y j) :
    let r : ℝ := 1 - 1 / (n : ℝ)
    let β : ℕ → ℝ := fun j => (1 / (n : ℝ)) * r ^ (n - j)
    let term : ℕ → ℝ := fun j => (y j ^ n / y (j - 1) ^ (n - 1)) ^ β j
    (y (a + m) ^ ((n : ℝ) * β (a + m)) / y (a - 1) ^ (((n : ℝ) - 1) * β a)) * term (a + m + 1) =
      y (a + m + 1) ^ ((n : ℝ) * β (a + m + 1)) / y (a - 1) ^ (((n : ℝ) - 1) * β a) := by
  intro r β term
  change (y (a + m) ^ ((n : ℝ) * β (a + m)) / y (a - 1) ^ (((n : ℝ) - 1) * β a)) *
    ((y (a + m + 1) ^ n / y (a + m + 1 - 1) ^ (n - 1)) ^ β (a + m + 1)) = _
  rw [prophet_exact_suffix_telescoping_identity_term_eval n hn (a + m + 1) y hy β]
  have hsub : a + m + 1 - 1 = a + m := by omega
  rw [hsub]
  have hcancel : (n : ℝ) * β (a + m) = ((n : ℝ) - 1) * β (a + m + 1) :=
    prophet_telescoping_weight_interior_cancel n (a + m) hn ham
  set C := y (a + m) ^ ((n : ℝ) * β (a + m))
  have hC_eq : y (a + m) ^ (((n : ℝ) - 1) * β (a + m + 1)) = C := by
    dsimp [C]
    rw [← hcancel]
  rw [hC_eq]
  have hC_ne : C ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (hy (a + m)) _)
  set D := y (a - 1) ^ (((n : ℝ) - 1) * β a)
  set N := y (a + m + 1) ^ ((n : ℝ) * β (a + m + 1))
  calc (C / D) * (N / C) = (C * N) / (D * C) := div_mul_div_comm C D N C
  _ = (N * C) / (D * C) := by rw [mul_comm C N]
  _ = N / D := mul_div_mul_right N D hC_ne

lemma prophet_exact_suffix_telescoping_identity_induction
    (n : ℕ) (hn : 2 ≤ n)
    (a : ℕ) (m : ℕ) (ham : a + m ≤ n)
    (y : ℕ → ℝ) (hy : ∀ j, 0 < y j) :
    let r : ℝ := 1 - 1 / (n : ℝ)
    let β : ℕ → ℝ := fun j => (1 / (n : ℝ)) * r ^ (n - j)
    let term : ℕ → ℝ := fun j => (y j ^ n / y (j - 1) ^ (n - 1)) ^ β j
    ∏ j ∈ Icc a (a + m), term j =
      y (a + m) ^ ((n : ℝ) * β (a + m)) / y (a - 1) ^ (((n : ℝ) - 1) * β a) := by
  intro r β term
  induction' m with m ih
  · rw [add_zero, Icc_self, prod_singleton]
    dsimp [term]
    exact prophet_exact_suffix_telescoping_identity_term_eval n hn a y hy β
  · have ham_lt : a + m < n := by omega
    have ham_le : a + m ≤ n := by omega
    have h_assoc : a + (m + 1) = a + m + 1 := by omega
    rw [h_assoc]
    have h_prod : ∏ j ∈ Icc a (a + m + 1), term j =
        (∏ j ∈ Icc a (a + m), term j) * term (a + m + 1) := by
      have hle : a ≤ a + m + 1 := by omega
      exact prod_Icc_succ_top hle term
    rw [h_prod, ih ham_le]
    exact prophet_exact_suffix_telescoping_identity_step n hn a m ham_lt y hy

lemma prophet_exact_suffix_telescoping_identity_hr_exp (n : ℕ) (hn : 2 ≤ n) :
    let r : ℝ := 1 - 1 / (n : ℝ)
    let β : ℕ → ℝ := fun j => (1 / (n : ℝ)) * r ^ (n - j)
    (n : ℝ) * β (n - 1) = r := by
  intro r β
  dsimp [β]
  have hn_ne : (n : ℝ) ≠ 0 := by
    have : 2 ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hsub : n - (n - 1) = 1 := by omega
  rw [hsub, pow_one]
  rw [← mul_assoc, mul_one_div_cancel hn_ne, one_mul]

open Finset in
/-- Exact suffix telescoping identity for bounded-cost prophet inequality (Lemma 2.2). -/
theorem prophet_exact_suffix_telescoping_identity (n k : ℕ) (hn : 2 ≤ n) (hk : k + 2 ≤ n)
    (x : ℕ → ℝ) (hx_anti : ∀ j < n, x (j + 1) < x j) (hx_pos : ∀ j ≤ n, 0 < x j) :
    let r : ℝ := 1 - 1 / (n : ℝ)
    let β : ℕ → ℝ := fun j => (1 / (n : ℝ)) * r ^ (n - j)
    let T : ℕ → ℝ := fun j =>
      if j < n then
        (x j - x (j + 1)) ^ n / (x (j - 1) - x j) ^ (n - 1)
      else
        (x n) ^ n / (x (n - 1)) ^ (n - 1)
    let ratio : ℕ → ℝ := fun j => x j / x (j - 1)
    (r ^ (n - k) + ∑ j ∈ Icc (k + 1) n, β j = 1) ∧
    (∏ j ∈ Icc (k + 1) n, (T j) ^ (β j) =
      ((1 - ratio n) ^ r / (1 - ratio (k + 1)) ^ (r ^ (n - k))) *
      (x n / (x k) ^ (r ^ (n - k)))) := by
  intro r β T ratio
  constructor
  · exact prophet_telescoping_weights_sum n k hn hk
  · set A : ℕ → ℝ := fun j => (x j) ^ n / (x (j - 1)) ^ (n - 1)
    set B : ℕ → ℝ := fun j => (1 - ratio (j + 1)) ^ n / (1 - ratio j) ^ (n - 1)
    have h_le : k + 1 ≤ n := by omega
    have hT_ico : ∀ j ∈ Ico (k + 1) n, T j = A j * B j := by
      intro j hj
      rw [mem_Ico] at hj
      dsimp [T]
      rw [if_pos hj.2]
      have hj1 : 1 ≤ j := by omega
      have hjn : j < n := hj.2
      have hx_dec0 : x j < x (j - 1) := by
        have : j - 1 < n := by omega
        have h_dec := hx_anti (j - 1) this
        have : j - 1 + 1 = j := by omega
        rwa [this] at h_dec
      have hx_dec1 : x (j + 1) < x j := hx_anti j hjn
      have hx_pos1 : 0 < x (j + 1) := hx_pos (j + 1) (by omega)
      have hfact := prophet_telescoping_term_factorization n x j hj1 hjn hx_dec0 hx_dec1 hx_pos1
      dsimp [A, B, ratio]
      exact hfact
    have hT_n : T n = A n := by
      dsimp [T, A]
      rw [if_neg (by omega)]
    have hA_pos : ∀ j ∈ Ico (k + 1) n, 0 ≤ A j := by
      intro j hj
      rw [mem_Ico] at hj
      have hj_pos : 0 < x j := hx_pos j (by omega)
      have hjm1_pos : 0 < x (j - 1) := hx_pos (j - 1) (by omega)
      exact le_of_lt (div_pos (pow_pos hj_pos n) (pow_pos hjm1_pos (n - 1)))
    have hB_pos : ∀ j ∈ Ico (k + 1) n, 0 ≤ B j := by
      intro j hj
      rw [mem_Ico] at hj
      have hj_pos : 0 < x j := hx_pos j (by omega)
      have hj1_pos : 0 < x (j + 1) := hx_pos (j + 1) (by omega)
      have hjm1_pos : 0 < x (j - 1) := hx_pos (j - 1) (by omega)
      have h_rnext : ratio (j + 1) < 1 := by
        dsimp [ratio]
        exact (div_lt_one hj_pos).mpr (hx_anti j hj.2)
      have h_rprev : ratio j < 1 := by
        dsimp [ratio]
        have hjm1_lt : j - 1 < n := by omega
        have h_dec := hx_anti (j - 1) hjm1_lt
        have : j - 1 + 1 = j := by omega
        rw [this] at h_dec
        exact (div_lt_one hjm1_pos).mpr h_dec
      have h1 : 0 < 1 - ratio (j + 1) := by linarith
      have h2 : 0 < 1 - ratio j := by linarith
      exact le_of_lt (div_pos (pow_pos h1 n) (pow_pos h2 (n - 1)))
    have h_split : ∏ j ∈ Icc (k + 1) n, (T j) ^ β j =
        (∏ j ∈ Ico (k + 1) n, B j ^ β j) * (∏ j ∈ Icc (k + 1) n, A j ^ β j) := by
      rw [← prod_Ico_mul_eq_prod_Icc h_le]
      have h1 : ∀ j ∈ Ico (k + 1) n, (T j) ^ β j = A j ^ β j * B j ^ β j := by
        intro j hj
        rw [hT_ico j hj, Real.mul_rpow (hA_pos j hj) (hB_pos j hj)]
      rw [prod_congr rfl h1, prod_mul_distrib]
      rw [hT_n]
      rw [show (∏ j ∈ Ico (k + 1) n, A j ^ β j) * (∏ j ∈ Ico (k + 1) n, B j ^ β j) * A n ^ β n =
        (∏ j ∈ Ico (k + 1) n, B j ^ β j) * ((∏ j ∈ Ico (k + 1) n, A j ^ β j) * A n ^ β n) by ring]
      rw [prod_Ico_mul_eq_prod_Icc h_le]
    rw [h_split]
    have h_prodA : ∏ j ∈ Icc (k + 1) n, (A j ^ β j) = x n / (x k) ^ (r ^ (n - k)) := by
      set y : ℕ → ℝ := fun j => if j ≤ n then x j else 1
      have hy : ∀ j, 0 < y j := by
        intro j
        dsimp [y]
        split_ifs with hj
        · exact hx_pos j hj
        · exact zero_lt_one
      have hA_eq : ∀ j ∈ Icc (k + 1) n, A j ^ β j = (y j ^ n / y (j - 1) ^ (n - 1)) ^ β j := by
        intro j hj
        rw [mem_Icc] at hj
        have hyj : y j = x j := by dsimp [y]; rw [if_pos hj.2]
        have hyjm1 : y (j - 1) = x (j - 1) := by
          dsimp [y]
          have : j - 1 ≤ n := by omega
          rw [if_pos this]
        dsimp [A]
        rw [hyj, hyjm1]
      rw [prod_congr rfl hA_eq]
      have h_ind := prophet_exact_suffix_telescoping_identity_induction n hn (k + 1) (n - (k + 1)) (by omega) y hy
      have h_add : k + 1 + (n - (k + 1)) = n := by omega
      rw [h_add] at h_ind
      rw [h_ind]
      have h_sub : k + 1 - 1 = k := by omega
      rw [h_sub]
      have hyn : y n = x n := by dsimp [y]; rw [if_pos (le_refl n)]
      have hyk : y k = x k := by dsimp [y]; rw [if_pos (by omega)]
      rw [hyn, hyk]
      have h_bn := prophet_telescoping_weight_boundary_n n hn
      have h_bk := prophet_telescoping_weight_boundary_k n k hn (by omega)
      rw [h_bn, Real.rpow_one]
      rw [h_bk]
    have h_prodB : ∏ j ∈ Ico (k + 1) n, (B j ^ β j) = (1 - ratio n) ^ r / (1 - ratio (k + 1)) ^ (r ^ (n - k)) := by
      have h_ico : Ico (k + 1) n = Icc (k + 1) (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        exact Ico_add_one_right_eq_Icc (k + 1) (n - 1)
      rw [h_ico]
      set y : ℕ → ℝ := fun j => if j < n then 1 - ratio (j + 1) else 1
      have hy : ∀ j, 0 < y j := by
        intro j
        dsimp [y]
        split_ifs with hj
        · dsimp [ratio]
          have hj1_pos : 0 < x (j + 1) := hx_pos (j + 1) (by omega)
          have hj_pos : 0 < x j := lt_trans hj1_pos (hx_anti j hj)
          have : x (j + 1) / x j < 1 := (div_lt_one hj_pos).mpr (hx_anti j hj)
          linarith
        · exact zero_lt_one
      have hB_eq : ∀ j ∈ Icc (k + 1) (n - 1), B j ^ β j = (y j ^ n / y (j - 1) ^ (n - 1)) ^ β j := by
        intro j hj
        rw [mem_Icc] at hj
        have hyj : y j = 1 - ratio (j + 1) := by
          dsimp [y]
          have : j < n := by omega
          rw [if_pos this]
        have hyjm1 : y (j - 1) = 1 - ratio j := by
          dsimp [y]
          have : j - 1 < n := by omega
          rw [if_pos this]
          have : j - 1 + 1 = j := by omega
          rw [this]
        dsimp [B]
        rw [hyj, hyjm1]
      rw [prod_congr rfl hB_eq]
      have h_ind := prophet_exact_suffix_telescoping_identity_induction n hn (k + 1) ((n - 1) - (k + 1)) (by omega) y hy
      have h_add : k + 1 + ((n - 1) - (k + 1)) = n - 1 := by omega
      rw [h_add] at h_ind
      rw [h_ind]
      have h_sub : k + 1 - 1 = k := by omega
      rw [h_sub]
      have hyn : y (n - 1) = 1 - ratio n := by
        dsimp [y]
        have : n - 1 < n := by omega
        rw [if_pos this]
        have : n - 1 + 1 = n := by omega
        rw [this]
      have hyk : y k = 1 - ratio (k + 1) := by
        dsimp [y]
        have : k < n := by omega
        rw [if_pos this]
      rw [hyn, hyk]
      have h_exp := prophet_exact_suffix_telescoping_identity_hr_exp n hn
      have h_bk := prophet_telescoping_weight_boundary_k n k hn (by omega)
      rw [h_exp, h_bk]
    rw [h_prodB, h_prodA]
