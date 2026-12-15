import AFTD.Prelude

/-!
# prescribed_signed_flow_residue_split

Topic: graphs   Node: 3c64564f03cb

Provenance: helper lemma. OP-3300 on prescribed signed-flow lifts. Generalizing the matching construction of OP-3190, related to arXiv:2612.06685 Appendix A.

Given q at least 3, B at least q−1, 1 ≤ h ≤ min(q−1,max(1,B+1−q)), and a positive residue f below q, split f modulo q into one to three positive residues below q. Their sum and the sum of their complements are both at most B, while the sum of their distances to the nearer endpoint is at least h.
-/

theorem prescribed_signed_flow_residue_split (q B h f : ℤ)
    (hq : 3 ≤ q) (hB : q - 1 ≤ B) (hh : 1 ≤ h ∧ h ≤ q - 1)
    (hc : h ≤ max 1 (B + 1 - q)) (hf : 1 ≤ f ∧ f < q) :
    ∃ (k : ℕ) (r : Fin k → ℤ), 1 ≤ k ∧ k ≤ 3 ∧ (∀ i, 1 ≤ r i ∧ r i < q) ∧
      q ∣ (∑ i, r i) - f ∧ (∑ i, r i) ≤ B ∧ q * k - (∑ i, r i) ≤ B ∧
      h ≤ ∑ i, min (r i) (q - r i) := by
  by_cases h1 : h ≤ f
  · by_cases h2 : h ≤ q - f
    · use 1, ![f]
      refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · simp; omega
      · simp
      · simp; omega
      · simp; omega
      · simp; omega
    · use 2, ![f / 2, f - f / 2]
      refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Fin.forall_fin_succ]; omega
      · rw [Fin.sum_univ_two]; simp
      · rw [Fin.sum_univ_two]; simp; omega
      · rw [Fin.sum_univ_two]; simp; omega
      · rw [Fin.sum_univ_two]; simp; omega
  · by_cases h2 : h ≤ q - f
    · use 2, ![(q + f) / 2, q + f - (q + f) / 2]
      refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Fin.forall_fin_succ]; omega
      · rw [Fin.sum_univ_two]; simp
      · rw [Fin.sum_univ_two]; simp; omega
      · rw [Fin.sum_univ_two]; simp; omega
      · rw [Fin.sum_univ_two]; simp; omega
    · use 3, ![f, q / 2, q - q / 2]
      refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Fin.forall_fin_succ]; omega
      · rw [Fin.sum_univ_three]; simp
      · rw [Fin.sum_univ_three]; simp; omega
      · rw [Fin.sum_univ_three]; simp; omega
      · rw [Fin.sum_univ_three]; simp; omega
