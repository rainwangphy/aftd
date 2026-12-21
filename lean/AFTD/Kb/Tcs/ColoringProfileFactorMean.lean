import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfilePairCharge

/-!
# coloring_profile_factor_mean

Topic: information   Node: 2043234937ff

Provenance: helper lemma. Harmonic row factors and effective incidence mass toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

Let B be a nonempty subset of a finite set F of rows. Suppose x≥0 and s+x≤1 on F, with x≥z on B, s,z positive. The harmonic mean of the factors on B is s+a for a≥z, s+a≤1. The mass sum of x/(s+x) on B is exactly |B|a/(s+a). The total mass lies between this value and this value plus (|F|−|B|)(1−s). The product on B is at least (s+a)^|B|.
-/

open Finset in
theorem coloring_profile_factor_mean {ι : Type} [DecidableEq ι]
    {F B : Finset ι} (hB : B ⊆ F) (hne : B.Nonempty) (x : ι → ℝ)
    {s z : ℝ} (hs : 0 < s) (hz : 0 < z) (hp : ∀ i ∈ F, 0 ≤ x i)
    (hl : ∀ i ∈ F, s+x i ≤ 1) (hzx : ∀ i ∈ B, z ≤ x i) :
    let M := ∑ i ∈ F, x i/(s+x i)
    ∃ a : ℝ, z ≤ a ∧ s+a ≤ 1 ∧
      (∑ i ∈ B, (s+x i)⁻¹)*(s+a) = B.card ∧
      (∑ i ∈ B, x i/(s+x i)) = B.card*(a/(s+a)) ∧
      (B.card : ℝ)*(a/(s+a)) ≤ M ∧ M ≤ B.card*(a/(s+a))+((F.card : ℝ)-B.card)*(1-s) ∧
      (s+a)^B.card ≤ ∏ i ∈ B, (s+x i) := by
  intro M
  obtain ⟨q,hq,hq1,hmean,_⟩ := ColoringPairs.average B (card_pos.mpr hne)
    (fun i => s+x i) (add_pos hs hz) (fun i h => add_le_add_right (hzx _ h) _) (fun i h => hl _ (hB h))
  have hq0 := (add_pos hs hz).trans_le hq
  refine ⟨q-s,by linarith,?_⟩
  rw [show s+(q-s)=q by ring]
  refine ⟨hq1,hmean,?_⟩
  have hd (i) (hi : i ∈ F) : 0 < s+x i := add_pos_of_pos_of_nonneg hs (hp i hi)
  have he : (∑ i ∈ B, x i/(s+x i)) = B.card*((q-s)/q) := by
    have h (i) (hi : i ∈ B) : x i/(s+x i) = 1-s*(s+x i)⁻¹ := by
      have := hd _ (hB hi)
      field_simp
      ring
    rw [sum_congr rfl h,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,
      (eq_div_iff hq0.ne').mpr hmean]
    field_simp
  refine ⟨he,?_,?_,?_⟩
  · rw [← he]
    exact sum_le_sum_of_subset_of_nonneg hB fun i hi _ => div_nonneg (hp i hi) (hd i hi).le
  · have hu (i) (hi : i ∈ F \ B) : x i/(s+x i) ≤ 1-s := by
      have hi' := (mem_sdiff.mp hi).1
      rw [div_le_iff₀ (hd _ hi')]
      linarith only [mul_le_mul_of_nonneg_left (hl i hi') hs.le]
    have ht := sum_le_sum hu
    rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hB,Nat.cast_sub (card_le_card hB)] at ht
    unfold M
    rw [← sum_sdiff hB,he,add_comm]
    exact add_le_add_right ht _
  · have h (i) (hi : i ∈ B) :
        Real.log q-Real.log (s+x i) ≤ q*(s+x i)⁻¹-1 := by
      rw [← Real.log_div hq0.ne' (hd _ (hB hi)).ne',← div_eq_mul_inv]
      exact Real.log_le_sub_one_of_pos (div_pos hq0 (hd _ (hB hi)))
    have ht := sum_le_sum h
    rw [sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      ← mul_sum,mul_comm q,hmean] at ht
    rw [← Real.log_le_log_iff (pow_pos hq0 _) (prod_pos fun i hi => hd _ (hB hi)),
      Real.log_pow,Real.log_prod (fun i hi => (hd _ (hB hi)).ne')]
    linarith only [ht]
