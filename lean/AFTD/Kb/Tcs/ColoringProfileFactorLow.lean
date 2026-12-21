import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileFactorFull
import AFTD.Kb.Tcs.ColoringProfileFactorBridge

/-!
# coloring_profile_factor_low

Topic: information   Node: 77f4184d886f

Provenance: helper lemma. Harmonic row factors and effective incidence mass toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

Under the full-support lemma hypotheses assume 2≤|B|≤t, s+a≤1 and s+x_i≤1. Let s+a be the harmonic mean of s+x_i. If M≤|B|a/(s+a)+(t−|B|)(1−s), then (s+a)^|B| times the total row charge C is at least one, strictly so for |B|<t.
-/

open Finset in
theorem coloring_profile_factor_low {ι : Type} (B : Finset ι) (x : ι → ℝ)
    {t : ℕ} (ht : 4 ≤ t) (hb : 2 ≤ B.card) (hbt : B.card ≤ t)
    {s a k M : ℝ} (hs : 0 < s) (ha : 0 < a) (ha1 : s+a ≤ 1)
    (hk : coloring_profile_factor_slope t (1-s) k)
    (hm0 : 0 ≤ M) (hm : M ≤ 51/50)
    (hpos : ∀ i ∈ B, 0 < x i) (hlim : ∀ i ∈ B, s+x i ≤ 1)
    (hcore : ∀ i ∈ B, x i ≤ (s+x i)^t)
    (hmean : (∑ i ∈ B, (s+x i)⁻¹)*(s+a) = B.card)
    (he : (∑ i ∈ B, x i/(s+x i)) = B.card*(a/(s+a)))
    (hcap : M ≤ B.card*(a/(s+a))+((t : ℝ)-B.card)*(1-s)) :
    let C := ∑ i ∈ B, ColoringFactor.g t k M s (x i)
    1 ≤ (s+a)^B.card*C ∧ (B.card < t → 1 < (s+a)^B.card*C) := by
  intro C
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hbn : B.Nonempty := card_pos.mp (by omega)
  have hbp : (0 : ℝ) < B.card := by exact_mod_cast card_pos.mpr hbn
  have hq := add_pos hs ha
  have hf := coloring_profile_factor_full B x ht hs ha hk hm0 hm hpos hcore he
  obtain ⟨hk0,hk1,_,_,hJ,hcut,hshort⟩ := hk
  have hm1 : 0 < 1-k*M := sub_pos.mpr ((mul_le_mul_of_nonneg_left hm hk0).trans_lt hk1)
  have hf' : 1-k*M ≤ t*(s+a)^t*(C/B.card)*(1-k*min M (t*(a/(s+a)))) := by
    apply le_of_mul_le_mul_right _ hbp
    rw [mul_right_comm _ (1-k*_),mul_assoc _ (C/B.card),div_mul_cancel₀ _ hbp.ne']
    exact hf
  rcases hbt.eq_or_lt with heq|hlt
  · rw [heq,sub_self,zero_mul,add_zero] at hcap
    rw [min_eq_left hcap,heq] at hf'
    rw [heq]
    refine ⟨le_of_mul_le_mul_right ?_ hm1,fun h => (lt_irrefl t h).elim⟩
    rw [mul_right_comm (t : ℝ),mul_div_cancel₀ _ ht0.ne',mul_comm C] at hf'
    rwa [one_mul]
  have hp (i) (hi : i ∈ B) :
      (s+x i)⁻¹^2/2 < ColoringFactor.g t k M s (x i) := by
    have hx := hpos _ hi
    have h1 := hshort (x i) hx (by linarith only [hlim i hi])
    rw [sub_sub_cancel] at h1
    have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_left hm ((t : ℝ)*(x i/(s+x i)))) hk0
    have h3 := h1.trans_le (mul_le_mul_of_nonneg_left (add_le_add_right h2 1) (by positivity))
    unfold ColoringFactor.g
    rw [inv_pow,← one_div,div_div,div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [h3]
  have hh (i) (_ : i ∈ B) :
      2*(s+a)*(s+x i)⁻¹ - 1 ≤ 2*(s+a)^2*((s+x i)⁻¹^2/2) := by
    linarith only [sq_nonneg ((s+a)*(s+x i)⁻¹-1)]
  have hsum := sum_lt_sum_of_nonempty hbn fun i hi =>
    (hh _ hi).trans_lt (mul_lt_mul_of_pos_left (hp _ hi) (by positivity))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_sum,
    mul_assoc 2,mul_comm (s+a) (∑ i ∈ B, (s+x i)⁻¹),hmean] at hsum
  have h2 : 1 < 2*(s+a)^2*(C/B.card) := by
    rw [← mul_div_assoc,lt_div_iff₀ hbp]
    unfold C
    linarith only [hsum]
  have he' : a/(s+a) ≤ 1-s := by
    rw [div_le_iff₀ hq]
    linarith only [mul_le_mul_of_nonneg_left ha1 hs.le]
  have hqu : 1-s-a/(s+a) ≤ 1-(s+a) := by
    have hv : a ≤ a/(s+a) := by rw [le_div_iff₀ hq]; exact mul_le_of_le_one_right ha.le ha1
    linarith only [hv]
  have h := coloring_profile_factor_bridge ht hb hlt (by linarith only [ha,ha1]) (by positivity) he'
    hq hqu hk0 hk1 hm hJ hcut hcap h2 hf'
  rw [mul_right_comm (B.card : ℝ) ((s+a)^B.card),mul_div_cancel₀ _ hbp.ne',mul_comm C] at h
  exact ⟨h.le,fun _ => h⟩
