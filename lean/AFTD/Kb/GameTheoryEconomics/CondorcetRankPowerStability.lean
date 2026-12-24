import AFTD.Prelude

/-!
# condorcet_rank_power_stability

Topic: social_choice   Node: e43666f69056

Provenance: helper lemma. OP-4157, IN-2587. For the five-gate test in the election question at https://hexagonmath.org/pdf/2611.00898v1. See the delayed polynomial comparison in state/campaigns/condorcet_four_tools/refresh_polynomials.md.

The sum of absolute differences of two probability mass functions grows by a factor at most k upon taking maxima of k independent samples from each. Apply this in each row conditional on a shared rank.
-/

lemma condorcet_rank_power_stability_sum_triangular_identity (n : ℕ) (d c : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1), d i * c j) +
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, d j * c i) =
    (∑ i ∈ Finset.range n, d i) * (∑ j ∈ Finset.range n, c j) := by
  induction' n with n ih
  · simp
  · rw [Finset.sum_range_succ (f := fun i => ∑ j ∈ Finset.range (i + 1), d i * c j)]
    rw [Finset.sum_range_succ (f := fun i => ∑ j ∈ Finset.range i, d j * c i)]
    rw [Finset.sum_range_succ (f := fun i => d i), Finset.sum_range_succ (f := fun j => c j)]
    rw [Finset.sum_range_succ (f := fun j => d n * c j)]
    have h1 : ∑ j ∈ Finset.range n, d n * c j = d n * ∑ j ∈ Finset.range n, c j := by
      rw [← Finset.mul_sum]
    have h2 : ∑ j ∈ Finset.range n, d j * c n = (∑ j ∈ Finset.range n, d j) * c n := by
      rw [← Finset.sum_mul]
    linarith [ih]

lemma condorcet_rank_power_stability_c_eq_sum (C : ℕ → ℝ) (c0 : C 0 = 0) (k : ℕ) :
    C k = ∑ j ∈ Finset.range k, (C (j+1) - C j) := by
  rw [Finset.sum_range_sub, c0, sub_zero]

lemma condorcet_rank_power_stability_pointwise_bound
    (D C : ℕ → ℝ) (c0 : C 0 = 0) (d0 : D 0 = 0) (cm : Monotone C) (i : ℕ) :
    |D (i+1) * C (i+1) - D i * C i| ≤
      (∑ j ∈ Finset.range (i+1), |D (i+1) - D i| * (C (j+1) - C j)) +
      (∑ j ∈ Finset.range i, |D (j+1) - D j| * (C (i+1) - C i)) := by
  have hid : D (i+1) * C (i+1) - D i * C i =
      (D (i+1) - D i) * C (i+1) + D i * (C (i+1) - C i) := by ring
  rw [hid]
  have htri := abs_add_le ((D (i+1) - D i) * C (i+1)) (D i * (C (i+1) - C i))
  have hc_nonneg : 0 ≤ C (i+1) := by
    rw [← c0]
    exact cm (Nat.zero_le (i+1))
  have hc_step_nonneg : 0 ≤ C (i+1) - C i := by
    have : C i ≤ C (i+1) := cm (Nat.le_succ i)
    linarith
  have hmul1 : |(D (i+1) - D i) * C (i+1)| = |D (i+1) - D i| * C (i+1) := by
    rw [abs_mul, abs_of_nonneg hc_nonneg]
  have hmul2 : |D i * (C (i+1) - C i)| = |D i| * (C (i+1) - C i) := by
    rw [abs_mul, abs_of_nonneg hc_step_nonneg]
  rw [hmul1, hmul2] at htri
  have hC_sum : C (i+1) = ∑ j ∈ Finset.range (i+1), (C (j+1) - C j) :=
    condorcet_rank_power_stability_c_eq_sum C c0 (i+1)
  have h1 : |D (i+1) - D i| * C (i+1) = ∑ j ∈ Finset.range (i+1), |D (i+1) - D i| * (C (j+1) - C j) := by
    rw [hC_sum, Finset.mul_sum]
  have hD_sum : D i = ∑ j ∈ Finset.range i, (D (j+1) - D j) :=
    condorcet_rank_power_stability_c_eq_sum D d0 i
  have hD_abs : |D i| ≤ ∑ j ∈ Finset.range i, |D (j+1) - D j| := by
    rw [hD_sum]
    exact Finset.abs_sum_le_sum_abs (fun j => D (j+1) - D j) (Finset.range i)
  have h2 : |D i| * (C (i+1) - C i) ≤ ∑ j ∈ Finset.range i, |D (j+1) - D j| * (C (i+1) - C i) := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hD_abs hc_step_nonneg
  linarith

lemma condorcet_rank_power_stability_one_step
    (n : ℕ) (D C : ℕ → ℝ)
    (d0 : D 0 = 0) (c0 : C 0 = 0) (cn : C n = 1)
    (cm : Monotone C) :
    (∑ i ∈ Finset.range n, |D (i+1) * C (i+1) - D i * C i|) ≤
      ∑ i ∈ Finset.range n, |D (i+1) - D i| := by
  have h_le : (∑ i ∈ Finset.range n, |D (i+1) * C (i+1) - D i * C i|) ≤
      ∑ i ∈ Finset.range n, ((∑ j ∈ Finset.range (i+1), |D (i+1) - D i| * (C (j+1) - C j)) +
                      (∑ j ∈ Finset.range i, |D (j+1) - D j| * (C (i+1) - C i))) :=
    Finset.sum_le_sum (fun i _ => condorcet_rank_power_stability_pointwise_bound D C c0 d0 cm i)
  rw [Finset.sum_add_distrib] at h_le
  have h_tri := condorcet_rank_power_stability_sum_triangular_identity n
    (fun i => |D (i+1) - D i|) (fun j => C (j+1) - C j)
  have hC_total : ∑ j ∈ Finset.range n, (C (j+1) - C j) = 1 := by
    rw [Finset.sum_range_sub, cn, c0, sub_zero]
  rw [hC_total, mul_one] at h_tri
  linarith

lemma condorcet_rank_power_stability_pow_monotone (F : ℕ → ℝ) (f0 : F 0 = 0) (fm : Monotone F) (k : ℕ) :
    Monotone (fun i => F i ^ k) := by
  intro a b hab
  have ha : 0 ≤ F a := by
    rw [← f0]
    exact fm (Nat.zero_le a)
  exact pow_le_pow_left₀ ha (fm hab) k

theorem condorcet_rank_power_stability
    (n k : ℕ) (F G : ℕ → ℝ)
    (f0 : F 0=0) (g0 : G 0=0) (fn : F n=1) (gn : G n=1)
    (fm : Monotone F) (gm : Monotone G) :
    (∑ i ∈ Finset.range n, |(F (i+1)^k-F i^k)-(G (i+1)^k-G i^k)|) ≤
      (k:ℝ)*∑ i ∈ Finset.range n, |(F (i+1)-F i)-(G (i+1)-G i)| := by
  induction' k with k ih
  · simp
  · by_cases hk : k = 0
    · subst hk
      simp
    · have h_decomp : ∀ i, (F (i+1)^(k+1) - F i^(k+1)) - (G (i+1)^(k+1) - G i^(k+1)) =
          ((F (i+1) - G (i+1)) * F (i+1)^k - (F i - G i) * F i^k) +
          ((F (i+1)^k - G (i+1)^k) * G (i+1) - (F i^k - G i^k) * G i) := by
        intro i
        have hF1 : F (i+1)^(k+1) = F (i+1) * F (i+1)^k := pow_succ' (F (i+1)) k
        have hF0 : F i^(k+1) = F i * F i^k := pow_succ' (F i) k
        have hG1 : G (i+1)^(k+1) = G (i+1) * G (i+1)^k := pow_succ' (G (i+1)) k
        have hG0 : G i^(k+1) = G i * G i^k := pow_succ' (G i) k
        rw [hF1, hF0, hG1, hG0]
        ring
      have h_sum_le : (∑ i ∈ Finset.range n, |(F (i+1)^(k+1) - F i^(k+1)) - (G (i+1)^(k+1) - G i^(k+1))|) ≤
          (∑ i ∈ Finset.range n, |(F (i+1) - G (i+1)) * F (i+1)^k - (F i - G i) * F i^k|) +
          (∑ i ∈ Finset.range n, |(F (i+1)^k - G (i+1)^k) * G (i+1) - (F i^k - G i^k) * G i|) := by
        have h_pt : ∀ i ∈ Finset.range n, |(F (i+1)^(k+1) - F i^(k+1)) - (G (i+1)^(k+1) - G i^(k+1))| ≤
            |(F (i+1) - G (i+1)) * F (i+1)^k - (F i - G i) * F i^k| +
            |(F (i+1)^k - G (i+1)^k) * G (i+1) - (F i^k - G i^k) * G i| := by
          intro i _
          rw [h_decomp i]
          exact abs_add_le _ _
        have h_sum := Finset.sum_le_sum h_pt
        rw [Finset.sum_add_distrib] at h_sum
        exact h_sum
      have h1 : (∑ i ∈ Finset.range n, |(F (i+1) - G (i+1)) * F (i+1)^k - (F i - G i) * F i^k|) ≤
          ∑ i ∈ Finset.range n, |(F (i+1) - F i) - (G (i+1) - G i)| := by
        have h_step := condorcet_rank_power_stability_one_step n (fun j => F j - G j) (fun j => F j ^ k)
          (by simp [f0, g0])
          (by simp [f0, zero_pow hk])
          (by simp [fn])
          (condorcet_rank_power_stability_pow_monotone F f0 fm k)
        have h_eq : (fun i => |(F (i+1) - G (i+1)) - (F i - G i)|) =
            (fun i => |(F (i+1) - F i) - (G (i+1) - G i)|) := by
          ext i
          congr 1
          ring
        rw [h_eq] at h_step
        exact h_step
      have h2 : (∑ i ∈ Finset.range n, |(F (i+1)^k - G (i+1)^k) * G (i+1) - (F i^k - G i^k) * G i|) ≤
          (k : ℝ) * ∑ i ∈ Finset.range n, |(F (i+1) - F i) - (G (i+1) - G i)| := by
        have h_step := condorcet_rank_power_stability_one_step n (fun j => F j ^ k - G j ^ k) G
          (by simp [f0, g0, zero_pow hk])
          g0
          gn
          gm
        have h_eq : (fun i => |(F (i+1)^k - G (i+1)^k) - (F i^k - G i^k)|) =
            (fun i => |(F (i+1)^k - F i^k) - (G (i+1)^k - G i^k)|) := by
          ext i
          congr 1
          ring
        rw [h_eq] at h_step
        linarith [h_step, ih]
      have h_cast : ((k + 1 : ℕ) : ℝ) = 1 + (k : ℝ) := by push_cast; ring
      rw [h_cast, add_mul, one_mul]
      linarith
