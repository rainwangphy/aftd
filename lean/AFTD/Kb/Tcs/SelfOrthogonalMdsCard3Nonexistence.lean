import AFTD.Prelude
import AFTD.Kb.Tcs.IsSelfOrthogonalMdsCode
import AFTD.Kb.Tcs.IsMdsCode

/-!
# self_orthogonal_mds_card3_nonexistence

Topic: information   Node: 3fa9b0518b83

Provenance: formalization of a published result. Source: arXiv:2611.30048 Proposition 4.9

For any finite field F with decidable equality of cardinality 3, there does not exist any subspace C of (Fin 4 → F) that is a self-orthogonal MDS code of length 4 and dimension 1.
-/

/-- Nonexistence of 3-ary [4, 1] self-orthogonal MDS codes (Proposition 4.9 of arXiv:2611.30048). -/
theorem self_orthogonal_mds_card3_nonexistence
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 3) :
    ¬ ∃ C : Subspace F (Fin 4 → F),
      is_self_orthogonal_mds_code 4 1 C := by
  rintro ⟨C, h_ortho, h_dim, h_dist⟩
  have h_nontriv : Nontrivial C := Module.nontrivial_of_finrank_pos (h_dim.symm ▸ Nat.zero_lt_one)
  obtain ⟨⟨v, hv⟩, hvnz⟩ := exists_ne (0 : C)
  have hv_ne_zero : v ≠ 0 := by
    rintro rfl
    exact hvnz (Subtype.ext rfl)
  have h_norm : 4 ≤ hammingNorm v := by
    have := h_dist v hv hv_ne_zero
    omega
  have hv_all_nz : ∀ i : Fin 4, v i ≠ 0 := by
    intro i
    have h_eq : (Finset.univ.filter (fun j => v j ≠ 0)) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      simpa [hammingNorm] using h_norm
    have : i ∈ Finset.univ := Finset.mem_univ i
    rw [← h_eq] at this
    exact (Finset.mem_filter.mp this).2
  have h_sq : ∀ i : Fin 4, v i * v i = 1 := by
    intro i
    let u : Fˣ := Units.mk0 (v i) (hv_all_nz i)
    have hu : u ^ (Fintype.card Fˣ) = 1 := pow_card_eq_one
    have h_card : Fintype.card Fˣ = 2 := by
      rw [Fintype.card_units, hF]
    rw [h_card] at hu
    have hu2 : (u : F) ^ 2 = (1 : F) := by
      rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
    have h_val : (u : F) = v i := Units.val_mk0 (hv_all_nz i)
    rw [h_val, sq] at hu2
    exact hu2
  have h_sum := h_ortho v hv v hv
  have h_sum_ones : (∑ i : Fin 4, v i * v i) = (4 : F) := by
    calc ∑ i : Fin 4, v i * v i = ∑ i : Fin 4, (1 : F) := Finset.sum_congr rfl (fun i _ => h_sq i)
    _ = 4 • (1 : F) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    _ = (4 : F) := by simp
  rw [h_sum_ones] at h_sum
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : CharP F 3 := charP_of_card_eq_prime hF
  have h_div : 3 ∣ 4 := (CharP.cast_eq_zero_iff F 3 4).mp h_sum
  revert h_div
  decide
