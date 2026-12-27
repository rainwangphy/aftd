import AFTD.Prelude

/-!
# dyadic_sum_lt_one

Topic: combinatorics   Node: 93b3de015bd8

Provenance: helper lemma. arXiv:2612.40891, Lemma 11 proof

For any natural number n and any binary vector f : Fin n → Fin 2, the dyadic sum ∑_{i=0}^{n-1} (1/2)^{i+1} f_i is strictly less than 1.
-/

/-- The sum of dyadic powers (1/2)^(i+1) for binary vectors is strictly less than 1. -/
theorem dyadic_sum_lt_one {n : ℕ} (f : Fin n → Fin 2) :
    (∑ i : Fin n, (1 / (2 : ℝ)) ^ (i.val + 1) * (f i : ℝ)) < 1 := by
  have hle : (∑ i : Fin n, (1 / (2 : ℝ)) ^ (i.val + 1) * (f i : ℝ))
      ≤ ∑ i : Fin n, (1 / (2 : ℝ)) ^ (i.val + 1) := by
    apply Finset.sum_le_sum
    intro i _
    have hf1 : (f i : ℝ) ≤ 1 := by
      have hlt : (f i).val < 2 := (f i).isLt
      have hle_nat : (f i).val ≤ 1 := Nat.lt_succ_iff.mp hlt
      exact_mod_cast hle_nat
    have hpow : 0 ≤ (1 / (2 : ℝ)) ^ (i.val + 1) := by positivity
    nlinarith
  have hgeom : (∑ i : Fin n, (1 / (2 : ℝ)) ^ (i.val + 1)) = 1 - (1/2 : ℝ)^n := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (1 / (2 : ℝ)) ^ (i + 1)) n]
    have h : ∀ n : ℕ, (∑ i ∈ Finset.range n, (1/2 : ℝ)^(i+1)) = 1 - (1/2 : ℝ)^n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
    exact h n
  have hpos : (0 : ℝ) < (1/2)^n := by positivity
  linarith [hle, hgeom, hpos]
