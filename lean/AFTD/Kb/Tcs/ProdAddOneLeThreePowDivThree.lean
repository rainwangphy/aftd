import AFTD.Prelude
import AFTD.Kb.Tcs.NatLeThreeRpowDivThree

/-!
# prod_add_one_le_three_pow_div_three

Topic: data_structures   Node: 7a3e44a430af

Provenance: helper lemma. scout/2612-15821-expresslists-authenticated-back-reference-proofs-with-two-p.md:2212

For any length-P vector v of natural numbers, the product ∏_{i : Fin P} (v i + 1) is at most 3^(((∑_{i : Fin P} v i) + P) / 3) in ℝ.
-/

/-- Product of (v i + 1) is at most 3^((∑ v i + P) / 3). -/
theorem prod_add_one_le_three_pow_div_three (P : ℕ) (v : Fin P → ℕ) :
    (∏ i : Fin P, ((v i : ℝ) + 1)) ≤ (3 : ℝ) ^ (((∑ i : Fin P, (v i : ℝ)) + (P : ℝ)) / 3) := by
  have hterm : ∀ i : Fin P, ((v i : ℝ) + 1) ≤ (3 : ℝ) ^ (((v i + 1 : ℕ) : ℝ) / 3) := by
    intro i
    simpa using nat_le_three_rpow_div_three (v i + 1) (Nat.succ_le_succ (Nat.zero_le (v i)))
  calc
    (∏ i : Fin P, ((v i : ℝ) + 1))
        ≤ ∏ i : Fin P, (3 : ℝ) ^ (((v i + 1 : ℕ) : ℝ) / 3) := by
          apply Finset.prod_le_prod
          · intro i _
            positivity
          · intro i _
            exact hterm i
    _ = (3 : ℝ) ^ (∑ i : Fin P, (((v i + 1 : ℕ) : ℝ) / 3)) := by
          rw [Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ = (3 : ℝ) ^ (((∑ i : Fin P, (v i : ℝ)) + (P : ℝ)) / 3) := by
          congr 1
          rw [← Finset.sum_div]
          congr 1
          simp only [Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
