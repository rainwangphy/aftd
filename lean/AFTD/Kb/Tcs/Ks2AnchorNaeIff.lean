import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2RotationUniformLoss

/-!
# ks2_anchor_nae_iff

Topic: np_completeness   Node: 56c8cc96689a

Provenance: helper lemma. Helper for OP-2182, arXiv:2611.27740, Problem 1.1 and Section 4. Direct two-sparse construction for the decision threshold with variable rational norm bound.

For an anchor threshold t with t less than one and greater than 1−2/D, the absolute mean of the signs on a set of size from two to D is at most t exactly when both signs occur.
-/

open Finset
open scoped BigOperators

structure ks2_anchor_bounds (D : ℕ) (t : ℝ) (ρ a : ℚ) : Prop where
  bound : 2 ≤ D
  half : 1/2 < t
  near : 1 - 2/(D:ℝ) < t
  lt_one : t < 1
  rho_pos : 0 < ρ
  rho_lt : ρ < 1
  small : (D:ℝ)*(ρ:ℝ)^2 < (1-t)/4
  anchor_gt : 1/2 < a
  anchor_lt : a < 1
  lower : 2*(a:ℝ)-1 ≤ t
  gap : t < 2*(a:ℝ)-1+(ρ:ℝ)^2/D

theorem ks2_anchor_parameters (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (D : ℕ) (hD : 2 ≤ D) :
    ∃ α ρ a : ℚ, 1 ≤ α ∧ ks2_anchor_bounds D (c * Real.sqrt (α:ℝ)) ρ a := by
  have hDr : (2:ℝ) ≤ D := by exact_mod_cast hD
  have hd : (0:ℝ) < D := by linarith
  let L := max (1 - 2/(D:ℝ)) (1/2)
  have hL : L < 1 := max_lt (sub_lt_self _ (by positivity)) (by norm_num)
  have hq : max 1 (L/c) < 1/c :=
    max_lt ((lt_div_iff₀ hc).2 (by linarith)) (div_lt_div_of_pos_right hL hc)
  obtain ⟨q,hqlo,hqhi⟩ := exists_rat_btwn hq
  obtain ⟨hq1,hqL⟩ := max_lt_iff.mp hqlo
  have hq0 : 0 ≤ (q:ℝ) := by linarith
  have hq1' : (1:ℚ) < q := by exact_mod_cast hq1
  let t := c * (q:ℝ)
  have ht : L < t := by simpa [t,mul_comm] using (div_lt_iff₀ hc).mp hqL
  have ht1 : t < 1 := by simpa [t,mul_comm] using (lt_div_iff₀ hc).mp hqhi
  obtain ⟨hnear,hhalf⟩ := max_lt_iff.mp ht
  have hδ : 0 < 1-t := sub_pos.mpr ht1
  have hsmall : (0:ℝ) < min 1 ((1-t)/4/(D:ℝ)) := lt_min (by norm_num) (by positivity)
  obtain ⟨ρ,hr0,hr⟩ := exists_rat_btwn hsmall
  obtain ⟨hr1,hrD⟩ := lt_min_iff.mp hr
  have hs : (D:ℝ)*(ρ:ℝ)^2 < (1-t)/4 := by
    have hs' := (lt_div_iff₀ hd).mp hrD
    have hsq : (ρ:ℝ)^2 ≤ ρ := by nlinarith [mul_nonneg hr0.le (sub_nonneg.mpr hr1.le)]
    linarith [mul_le_mul_of_nonneg_left hsq hd.le]
  have ha : max (1/2:ℝ) ((1+t-(ρ:ℝ)^2/D)/2) < (1+t)/2 := by
    have hh : 0 < (ρ:ℝ)^2/D := by positivity
    exact max_lt (by linarith) (by linarith)
  obtain ⟨a,halo,hahi⟩ := exists_rat_btwn ha
  obtain ⟨ha0,hagap⟩ := max_lt_iff.mp halo
  have ha1 : (a:ℝ) < 1 := by linarith
  have haq : (1:ℚ) < 2*a := by exact_mod_cast (show (1:ℝ) < 2*(a:ℝ) by linarith)
  refine ⟨q^2,ρ,a,by nlinarith only [hq1',sq_nonneg (q-1)],?_⟩
  rw [Rat.cast_pow,Real.sqrt_sq hq0]
  change ks2_anchor_bounds D t ρ a
  exact ⟨hD,hhalf,hnear,ht1,by exact_mod_cast hr0,by exact_mod_cast hr1,hs,
    by linarith only [haq],by exact_mod_cast ha1,by linarith,by linarith⟩

theorem ks2_anchor_filler {D : ℕ} {t : ℝ} {ρ a : ℚ} (h : ks2_anchor_bounds D t ρ a)
    (W : ℚ) (hW : 0 ≤ W) (hw : W ≤ D) :
    0 < 1-a-W*ρ^2 ∧ 1-a-W*ρ^2 < a ∧ ρ^2 < 1-a-W*ρ^2 := by
  have hD : (2:ℝ) ≤ D := by exact_mod_cast h.bound
  have hw' : (W:ℝ) ≤ D := by exact_mod_cast hw
  have h1 := mul_le_mul_of_nonneg_right hw' (sq_nonneg (ρ:ℝ))
  have h2 := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ D by linarith) (sq_nonneg (ρ:ℝ))
  have hf : (ρ:ℝ)^2 < 1-(a:ℝ)-(W:ℝ)*(ρ:ℝ)^2 := by
    linarith only [h1,h2,h.lower,h.small,h.lt_one]
  have hf' : ρ^2 < 1-a-W*ρ^2 := by exact_mod_cast hf
  exact ⟨lt_of_le_of_lt (sq_nonneg ρ) hf',by linarith [h.anchor_gt,mul_nonneg hW (sq_nonneg ρ)],hf'⟩

theorem ks2_anchor_weight {D : ℕ} {t : ℝ} {ρ a : ℚ} (h : ks2_anchor_bounds D t ρ a)
    (k : ℕ) (hk : 2 ≤ k) (hkD : k ≤ D) :
    0 < 1/(2*(k:ℚ)) ∧ 1/(2*(k:ℚ))*(ρ^2+1) < a ∧
      t < 2*(a:ℝ)-1+2*((1/(2*(k:ℚ)):ℚ):ℝ)*(ρ:ℝ)^2 := by
  have hkq : (2:ℚ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℚ) < k := by linarith
  have hr : ρ^2 < 1 := by nlinarith [h.rho_pos,h.rho_lt]
  refine ⟨by positivity,?_,?_⟩
  · apply lt_trans _ h.anchor_gt
    rw [one_div,inv_mul_eq_div]
    exact (div_lt_iff₀ (by positivity : (0:ℚ) < 2*k)).mpr (by linarith)
  · have hkr : (0:ℝ) < k := by exact_mod_cast hk0
    have hle : (k:ℝ) ≤ D := by exact_mod_cast hkD
    push_cast
    have he : 2 * (1/(2*(k:ℝ))) * (ρ:ℝ)^2 = (ρ:ℝ)^2/k := by field_simp
    rw [he]
    exact h.gap.trans_le (add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg _) hkr hle) _)

theorem ks2_anchor_forced {ι : Type*} [Fintype ι] (w : ι → ℝ) (s : ι → Bool) (t : ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (hm : |∑ i, ks2_sign (s i) * w i| ≤ t)
    (a i : ι) (hi : a ≠ i) (hg : t < 2*w a - 1 + 2*w i) : s i ≠ s a := by
  classical
  intro he
  let g := fun j => ks2_sign (s a) * (ks2_sign (s j) * w j) + w j
  have hg0 (j : ι) : 0 ≤ g j := by
    unfold g
    cases s a <;> cases s j <;> simp [ks2_sign] <;> linarith [hw j]
  have hsub : ∑ j ∈ ({a,i} : Finset ι), g j ≤ ∑ j, g j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hg0 j)
  have hself (j : ι) (hj : s j = s a) : g j = 2*w j := by
    unfold g
    rw [hj]
    cases s a <;> simp [ks2_sign] <;> ring
  rw [sum_insert (by simpa using hi : a ∉ ({i} : Finset ι)),sum_singleton,
    hself a rfl,hself i he] at hsub
  have hb : ks2_sign (s a) * (∑ j, ks2_sign (s j) * w j) ≤ t := by
    cases s a with
    | false => simpa [ks2_sign] using neg_le.mp ((abs_le.mp hm).1)
    | true => simpa [ks2_sign] using (abs_le.mp hm).2
  unfold g at hsub
  rw [sum_add_distrib,← mul_sum,ht] at hsub
  linarith only [hg,hsub,hb]

theorem ks2_anchor_nae_iff {D : ℕ} {t : ℝ} {ρ a : ℚ} (h : ks2_anchor_bounds D t ρ a)
    {V : Type*} (s : Finset V) (hs : 2 ≤ s.card) (hd : s.card ≤ D) (f : V → Bool) :
    |∑ i ∈ s, ks2_sign (f i)| / s.card ≤ t ↔ ¬ ∃ b : Bool, ∀ i ∈ s, f i = b := by
  classical
  have hcard : (2:ℝ) ≤ s.card := by exact_mod_cast hs
  have hpos : (0:ℝ) < s.card := by linarith
  rw [div_le_iff₀ hpos]
  constructor
  · rintro hm ⟨b,hb⟩
    have he : (∑ i ∈ s, ks2_sign (f i)) = (s.card:ℝ) * ks2_sign b := by
      calc
        _ = ∑ _i ∈ s, ks2_sign b := sum_congr rfl (fun i hi => by rw [hb i hi])
        _ = _ := by rw [sum_const,nsmul_eq_mul]
    have hsign : |ks2_sign b| = 1 := by cases b <;> simp [ks2_sign]
    rw [he,abs_mul,hsign,abs_of_pos hpos,mul_one] at hm
    linarith [mul_lt_mul_of_pos_right h.lt_one hpos]
  · intro hn
    have H (b : Bool) : ∃ j ∈ s, f j ≠ b := by
      by_contra! h'
      exact hn ⟨b,h'⟩
    obtain ⟨j,hj,hj'⟩ := H true
    obtain ⟨i,hi,hi'⟩ := H false
    have hu : (∑ v ∈ s, ks2_sign (f v)) ≤ (s.card:ℝ) - 2 := by
      calc
        _ ≤ ∑ v ∈ s, ((1:ℝ) - if v=j then 2 else 0) := by
          refine sum_le_sum fun v _ => ?_
          by_cases hv : v=j
          · subst v
            norm_num [ks2_sign,hj']
          · cases f v <;> norm_num [ks2_sign,hv]
        _ = _ := by rw [sum_sub_distrib,sum_ite_eq',if_pos hj,sum_const,nsmul_eq_mul,mul_one]
    have hl : -((s.card:ℝ)-2) ≤ ∑ v ∈ s, ks2_sign (f v) := by
      calc
        _ = ∑ v ∈ s, ((if v=i then 2 else 0) - (1:ℝ)) := by
          rw [sum_sub_distrib,sum_ite_eq',if_pos hi,sum_const,nsmul_eq_mul,mul_one]; ring
        _ ≤ _ := by
          refine sum_le_sum fun v _ => ?_
          by_cases hv : v=i
          · subst v
            have ht : f i = true := by
              cases hf : f i with
              | false => exact (hi' hf).elim
              | true => rfl
            norm_num [ks2_sign,ht]
          · cases f v <;> norm_num [ks2_sign,hv]
    refine (abs_le.mpr ⟨hl,hu⟩).trans ?_
    have hd' : (s.card:ℝ) ≤ D := by exact_mod_cast hd
    have hD : (0:ℝ) < D := hpos.trans_le hd'
    have hnear := (lt_div_iff₀ hD).mp (show 1-t < 2/(D:ℝ) by linarith [h.near])
    linarith [mul_le_mul_of_nonneg_left hd' (sub_nonneg.mpr h.lt_one.le)]
