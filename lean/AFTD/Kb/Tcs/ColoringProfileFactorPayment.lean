import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileFactorMean
import AFTD.Kb.Tcs.ColoringProfileFactorLow
import AFTD.Kb.Tcs.ColoringProfileFactorFloor
import AFTD.Kb.Tcs.ColoringProfileFactorFull

/-!
# coloring_profile_factor_payment

Topic: information   Node: 76ec01333392

Provenance: helper lemma. Harmonic row factors and effective incidence mass toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

For t≥4 rows and supports of sizes at least two with one proper support, put x_i=z times the incident count, d_i=s+x_i. Let s,z>0 and assume a slope exists or (51/50)(s+z)≤t(s+z)^t with k=50/51. If d_i≤1, x_i≤d_i^t and the sum of x_i/d_i is at most 51/50, the sum of z divided by the product on each support is strictly below one.
-/

open Finset in
theorem coloring_profile_factor_payment {ι : Type} [DecidableEq ι] {q t : ℕ}
    (A : Finset (Fin q)) (B : Fin q → Finset ι) (F : Finset ι)
    (ht : 4 ≤ t) (hcard : F.card = t)
    (hf : ∀ x ∈ A, B x ⊆ F) (hb : ∀ x ∈ A, 2 ≤ (B x).card)
    (hp : ∃ x ∈ A, (B x).card < t)
    {z s k : ℝ} (hz : 0 < z) (hs : 0 < s)
    (hk : coloring_profile_factor_slope t (1-s) k ∨ (k = 50/51 ∧ 51/50*(s+z) ≤ t*(s+z)^t)) :
    let X (i) := ((A.filter (fun x => i ∈ B x)).card : ℝ)*z
    let d (i) := s+X i
    let M := ∑ i ∈ F, X i / d i
    (∀ i ∈ F, d i ≤ 1) →
    (∀ i ∈ F, X i ≤ (d i)^t) →
    M ≤ 51/50 →
    (∑ x ∈ A, z/∏ i ∈ B x, d i) < 1 := by
  intro X d M hlim hcore hm
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hx (i) : 0 ≤ X i := by unfold X; positivity
  have hd (i) : 0 < d i := add_pos_of_pos_of_nonneg hs (hx i)
  have hm0 : 0 ≤ M := sum_nonneg fun i _ => div_nonneg (hx i) (hd i).le
  let g (i) := ColoringFactor.g t k M s (X i)
  have hrow (i) (_ : i ∈ F) :
      X i*g i ≤ (1+k*(t*(X i/d i)-M))/t := by
    rcases (hx i).eq_or_lt with he|he
    · rw [← he,zero_mul,zero_div,mul_zero,zero_sub,mul_neg,← sub_eq_add_neg]
      apply div_nonneg _ ht0.le
      rcases hk with hk|⟨rfl,_⟩
      · exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hm hk.1).trans hk.2.1.le)
      linarith only [hm]
    unfold g ColoringFactor.g d
    exact le_of_eq (by field_simp)
  have hcol (x) (h : x ∈ A) :
      z/(∏ i ∈ B x, d i) ≤ ∑ i ∈ B x, z*g i ∧
      ((B x).card < t → z/(∏ i ∈ B x, d i) < ∑ i ∈ B x, z*g i) := by
    have hbx := hb x h
    have hbn : (B x).Nonempty := card_pos.mp (by omega)
    have hbt := (card_le_card (hf x h)).trans hcard.le
    have hzx (i) (hi : i ∈ B x) : z ≤ X i := by
      have hn : 1 ≤ (A.filter (fun y => i ∈ B y)).card :=
        card_pos.mpr ⟨x,mem_filter.mpr ⟨h,hi⟩⟩
      exact le_mul_of_one_le_left hz.le (by exact_mod_cast hn)
    obtain ⟨a,hza,ha1,hmean,he,_,hcap,hw⟩ := coloring_profile_factor_mean (hf x h) hbn X hs hz
      (fun i _ => hx i) hlim hzx
    rw [hcard] at hcap
    have ha := hz.trans_le hza
    have hlow : 1 ≤ (s+a)^(B x).card*(∑ i ∈ B x, g i) ∧
        ((B x).card < t → 1 < (s+a)^(B x).card*(∑ i ∈ B x, g i)) := by
      rcases hk with hk|⟨rfl,hfloor⟩
      · exact coloring_profile_factor_low (B x) X ht hbx hbt hs ha ha1 hk hm0 hm
          (fun i hi => hz.trans_le (hzx i hi)) (fun i hi => hlim i (hf x h hi))
          (fun i hi => hcore i (hf x h hi)) hmean he hcap
      exact coloring_profile_factor_floor (B x) X ht hbx hbt hs hz hza hfloor hm
        (fun i hi => hz.trans_le (hzx i hi)) hmean
    have hsmall : z/(∏ i ∈ B x, d i) ≤ z/(s+a)^(B x).card :=
      div_le_div_of_nonneg_left hz.le (by positivity) hw
    rw [← mul_sum]
    refine ⟨hsmall.trans ?_,fun hlt => hsmall.trans_lt ?_⟩
    · rw [div_le_iff₀ (by positivity),mul_assoc,mul_comm (∑ i ∈ B x, g i)]
      exact le_mul_of_one_le_right hz.le hlow.1
    rw [div_lt_iff₀ (by positivity),mul_assoc,mul_comm (∑ i ∈ B x, g i)]
    exact lt_mul_of_one_lt_right hz (hlow.2 hlt)
  obtain ⟨y,hy,hy'⟩ := hp
  have hcols := sum_lt_sum (fun x hx => (hcol x hx).1) ⟨y,hy,(hcol y hy).2 hy'⟩
  have hcount : (∑ x ∈ A, ∑ i ∈ B x, z*g i) = ∑ i ∈ F, X i*g i := by
    calc
      _ = ∑ x ∈ A, ∑ i ∈ F, if i ∈ B x then z*g i else 0 := by
        refine sum_congr rfl fun x hx => ?_
        rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hf x hx)]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc]
  rw [hcount] at hcols
  refine (hcols.trans_le (sum_le_sum hrow)).trans_le (le_of_eq ?_)
  rw [← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_sub_distrib,
    ← mul_sum,sum_const,nsmul_eq_mul,hcard,mul_one,show (∑ i ∈ F, X i/d i) = M by rfl,
    sub_self,mul_zero,add_zero,div_self ht0.ne']
