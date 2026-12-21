import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileLongScalar
import AFTD.Kb.Tcs.ColoringProfileFactorFull

/-!
# coloring_profile_factor_floor

Topic: information   Node: 278427589bf8

Provenance: helper lemma. Harmonic row factors and effective incidence mass toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

Suppose 4≤t, 2≤|B|≤t, 0<z≤a and s>0 with (51/50)(s+z)≤t(s+z)^t. If M≤51/50 and s+a is the harmonic mean of s+x_i for positive x_i on B, then the sum of row charges at k=50/51 times (s+a)^|B| is at least one, strictly when |B|<t.
-/

open Finset in
theorem coloring_profile_factor_floor {ι : Type} (B : Finset ι) (x : ι → ℝ)
    {t : ℕ} (ht : 4 ≤ t) (hb : 2 ≤ B.card) (hbt : B.card ≤ t)
    {s a M z : ℝ} (hs : 0 < s) (hz : 0 < z) (ha : z ≤ a)
    (hh : (51/50)*(s+z) ≤ t*(s+z)^t) (hm : M ≤ 51/50)
    (hpos : ∀ i ∈ B, 0 < x i) (hmean : (∑ i ∈ B, (s+x i)⁻¹)*(s+a) = B.card) :
    let C := ∑ i ∈ B, ColoringFactor.g t (50/51) M s (x i)
    1 ≤ (s+a)^B.card*C ∧ (B.card < t → 1 < (s+a)^B.card*C) := by
  intro C
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hp := hz.trans_le ha
  have hq := add_pos hs hp
  have hq' := add_pos hs hz
  have hqa : s+z ≤ s+a := add_le_add_right ha s
  have hq5 : 51/50 < 2*(s+z) := by
    by_contra! hn
    have hle : s+z ≤ 51/100 := by linarith
    have hg : (51/50 : ℝ)*(s+z) ≤ t*(s+z)^t := hh
    have h4 : 51/50 ≤ (t : ℝ)*(s+z)^(t-1) := by
      apply le_of_mul_le_mul_right _ hq'
      rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega)]
      exact hg
    have h5 := h4.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq'.le hle (t-1))
      (Nat.cast_nonneg _))
    have hsmall (n : ℕ) (hn : 4 ≤ n) : (n : ℝ)*(51/100 : ℝ)^n < 1/2 := by
      induction n,hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
        rw [Nat.cast_succ,pow_succ]
        linarith only [ih,mul_nonneg (show 0 ≤ 49*(n : ℝ)-51 by linarith)
          (show 0 ≤ (51/100 : ℝ)^n by positivity)]
    have hm' := hsmall t ht
    rw [show (51/100 : ℝ)^t = (51/100 : ℝ)^(t-1)*(51/100) by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)]] at hm'
    linarith only [hm',h5]
  have h2 := hq5.trans_le
    (mul_le_mul_of_nonneg_left hqa (by norm_num : (0 : ℝ) ≤ 2))
  have hf : 51/50*(s+a) ≤ t*(s+a)^t := by
    have h0 : 51/50 ≤ (t : ℝ)*(s+z)^(t-1) := by
      apply le_of_mul_le_mul_right _ hq'
      rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega)]
      exact hh
    have h1 := h0.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq'.le hqa _) ht0.le)
    have h' := mul_le_mul_of_nonneg_right h1 hq.le
    rwa [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega)] at h'
  have hg : (50/51 : ℝ)*B.card ≤ C*(s+a) := by
    rw [← hmean,← mul_assoc,mul_sum]
    apply mul_le_mul_of_nonneg_right _ hq.le
    refine sum_le_sum fun i hi => ?_
    have hx := hpos i hi
    unfold ColoringFactor.g
    rw [le_div_iff₀ (by positivity)]
    have he : (s+x i)⁻¹*(t*x i) = (t : ℝ)*(x i/(s+x i)) := by rw [div_eq_mul_inv]; ring
    linarith only [he,hm]
  have hi : (50/51 : ℝ)*(B.card : ℝ)*(s+a)^B.card ≤ (s+a)^B.card*C*(s+a) := by
    linarith only [mul_le_mul_of_nonneg_left hg (pow_nonneg hq.le B.card)]
  rcases hbt.eq_or_lt with he|he
  · refine ⟨le_of_mul_le_mul_right ?_ hq,fun h => (he.not_lt h).elim⟩
    rw [one_mul,he]
    rw [he] at hi
    linarith only [hf,hi]
  have hh' := coloring_profile_long_scalar t 2 B.card (by decide) hb he (s+a) 1 ((51/50*(s+a))/t)
    hq zero_lt_one (by positivity)
    (by rw [mul_div_cancel₀ _ ht0.ne',one_pow,mul_one,Nat.cast_ofNat]
        linarith only [mul_lt_mul_of_pos_right h2 hq])
    (by rw [div_le_iff₀ ht0,mul_comm ((s+a)^t)]; exact hf)
  rw [mul_div_cancel₀ _ ht0.ne',one_pow,mul_one] at hh'
  have hlt : 1 < (s+a)^B.card*C :=
    lt_of_mul_lt_mul_right (by rw [one_mul]; linarith only [hh',hi]) hq.le
  exact ⟨hlt.le,fun _ => hlt⟩
