import AFTD.Prelude
import AFTD.Kb.NumberTheory.OeisA347855

/-!
# oeis_a347855_subsequence_three_mul

Topic: elementary_number_theory   Node: e2eb1cef3035

Provenance: formalization of a published result. Source: arXiv:2612.38078 Eq. (2)

For every natural number m, the rational number oeis_a347855 (3 * m) equals ((12 * m).factorial * m.factorial : ℚ) / ((6 * m).factorial * (4 * m).factorial * (3 * m).factorial).
-/

lemma oeis_a347855_subsequence_three_mul_prod (m : ℕ) :
    (∏ k ∈ Finset.Icc 1 (3 * m), (3 * m + 3 * k)) * m.factorial = 3 ^ (3 * m) * (4 * m).factorial := by
  rw [← Finset.Ico_add_one_right_eq_Icc]
  have h1 : (∏ k ∈ Finset.Ico 1 (3 * m + 1), (3 * m + 3 * k)) =
            ∏ k ∈ Finset.Ico 1 (3 * m + 1), (3 * (m + k)) := by
    apply Finset.prod_congr rfl
    intro k _
    ring
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const]
  simp only [Nat.card_Ico, add_tsub_cancel_right]
  have h2 : ∏ k ∈ Finset.Ico 1 (3 * m + 1), (m + k) = ∏ k ∈ Finset.Ico (1 + m) (3 * m + 1 + m), k := by
    exact Finset.prod_Ico_add id 1 (3 * m + 1) m
  have hm1 : 1 + m = m + 1 := by omega
  have hm2 : 3 * m + 1 + m = 4 * m + 1 := by omega
  rw [hm1, hm2] at h2
  rw [h2]
  have h_split : (∏ k ∈ Finset.Ico 1 (m + 1), k) * ∏ k ∈ Finset.Ico (m + 1) (4 * m + 1), k =
      ∏ k ∈ Finset.Ico 1 (4 * m + 1), k := by
    apply Finset.prod_Ico_consecutive
    · omega
    · omega
  rw [Finset.prod_Ico_id_eq_factorial, Finset.prod_Ico_id_eq_factorial] at h_split
  calc (3 ^ (3 * m) * ∏ k ∈ Finset.Ico (m + 1) (4 * m + 1), k) * m.factorial
    _ = 3 ^ (3 * m) * (m.factorial * ∏ k ∈ Finset.Ico (m + 1) (4 * m + 1), k) := by ring
    _ = 3 ^ (3 * m) * (4 * m).factorial := by rw [h_split]

/-- At indices divisible by 3, a_{3m} equals the factorial ratio (12m)! m! / ((6m)! (4m)! (3m)!). -/
theorem oeis_a347855_subsequence_three_mul (m : ℕ) :
    oeis_a347855 (3 * m) =
      ((12 * m).factorial * m.factorial : ℚ) /
        ((6 * m).factorial * (4 * m).factorial * (3 * m).factorial) := by
  have hP := oeis_a347855_subsequence_three_mul_prod m
  have hP_q : ((∏ k ∈ Finset.Icc 1 (3 * m), (3 * m + 3 * k) : ℕ) : ℚ) * (m.factorial : ℚ) =
      (3 : ℚ) ^ (3 * m) * ((4 * m).factorial : ℚ) := by
    exact_mod_cast congrArg Nat.cast hP
  have hP_ne : ((∏ k ∈ Finset.Icc 1 (3 * m), (3 * m + 3 * k) : ℕ) : ℚ) ≠ 0 := by
    have : 0 < ∏ k ∈ Finset.Icc 1 (3 * m), (3 * m + 3 * k) := by
      apply Finset.prod_pos
      intro k hk
      rw [Finset.mem_Icc] at hk
      omega
    positivity
  dsimp [oeis_a347855]
  have h4 : 4 * (3 * m) = 12 * m := by ring
  have h2 : 2 * (3 * m) = 6 * m := by ring
  rw [h4, h2]
  field_simp
  exact hP_q.symm
