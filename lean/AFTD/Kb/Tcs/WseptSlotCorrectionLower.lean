import AFTD.Prelude
import AFTD.Kb.Tcs.WseptSlotCorrection
import AFTD.Kb.Tcs.WseptRoundingVariance
import AFTD.Kb.Tcs.C

/-!
# wsept_slot_correction_lower

Topic: approximation   Node: 54e225ec6f92

Provenance: helper lemma. OP-3624, integral WSEPT comparison and sharp independent three-wave lists. Related to arXiv:2611.30731, Theorem 3 and Lemma 4.

For any integer u at least two, the sum of the slot corrections of numbers in the unit interval is at least minus the distance of their sum from one.
-/

namespace SlotBound
open Finset
noncomputable section

lemma tail_pos {u x : ℝ} (hu : 2 ≤ u) (hx : x ≤ 1) (hb : u ≤ (u+1)*x) :
    0 ≤ wsept_slot_correction u x := by
  have h1 : 1 < (u+1)*x := by linarith
  have h2 : 1 < u*x := by
    by_contra! h
    have : x ≤ 1/2 := by nlinarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ x by nlinarith)]
    linarith
  unfold wsept_slot_correction
  rw [if_neg h1.not_ge,if_neg h2.not_ge,max_eq_right (by linarith)]
  have up : 0 < u := by linarith
  have eu : 1/u * u = 1 := div_mul_cancel₀ 1 up.ne'
  have inv : 1/u ≤ 1/2 := (div_le_iff₀ up).mpr (by linarith)
  have hw : ((u+1)*x-u)^2 ≤ (u+1)*x-u := by
    nlinarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ u+1 by linarith)]
  have hprod := mul_le_mul_of_nonneg_left hw (show 0 ≤ 1-1/u by linarith)
  have he : x - 1/u - (1-1/u)*((u+1)*x-u) = (1-x)*(u-1-1/u) := by
    field_simp
    ring
  linarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ u-1-1/u by linarith)]

lemma neg_bound {u x : ℝ} (hu : 2 ≤ u) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hn : wsept_slot_correction u x < 0) :
    1 < (u+1)*x ∧ 1 ≤ (u+1)*(wsept_slot_correction u x + x) := by
  have hm : (u+1)*x ≤ u := le_of_not_ge fun h => hn.not_ge (tail_pos hu hx' h)
  unfold wsept_slot_correction at *
  split_ifs at hn ⊢ with h h'
  · exact False.elim (hn.not_ge (mul_nonneg hx (sub_nonneg.mpr h)))
  · have a : 1 < (u+1)*x := by linarith
    refine ⟨a, ?_⟩
    have he : (u+1)*((1-u*x)*(1-(u+1)*x)+x) =
        1 + u*((u+1)*x-1)^2 := by ring
    rw [he]
    nlinarith [mul_nonneg (show 0 ≤ u by linarith) (sq_nonneg ((u+1)*x-1))]
  · rw [max_eq_left (by linarith)] at hn
    have := (div_lt_iff₀ (show 0 < u by linarith)).mpr
      (show 1 < x*u by nlinarith)
    norm_num at hn this
    linarith

lemma g_nonneg {u x : ℝ} (hu : 2 ≤ u) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ wsept_slot_correction u x + x := by
  by_cases hn : wsept_slot_correction u x < 0
  · have := (neg_bound hu hx hx' hn).2
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (u+1)*(wsept_slot_correction u x + x))
      (by linarith : 0 < u+1)
  linarith

lemma with_tail {ι : Type} {u : ℝ} (hu : 2 ≤ u) (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1)
    (hi : ∃ i ∈ s, u < (u+1)*x i) :
    -|(∑ i ∈ s, x i) - 1| ≤ ∑ i ∈ s, wsept_slot_correction u (x i) := by
  classical
  obtain ⟨i,hi,hit⟩ := hi
  have hp := tail_pos hu (hx i hi).2 hit.le
  by_cases hn : ∃ j ∈ s, wsept_slot_correction u (x j) < 0
  · obtain ⟨j,hj,hg⟩ := hn
    have ne : j ≠ i := by rintro rfl; linarith
    let z := fun a => wsept_slot_correction u (x a) + x a
    have hsum : z j ≤ ∑ a ∈ s.erase i, z a :=
      single_le_sum (f:=z) (fun a ha => g_nonneg hu (hx a (mem_of_mem_erase ha)).1
        (hx a (mem_of_mem_erase ha)).2) (mem_erase.mpr ⟨ne,hj⟩)
    have hle : z i + z j ≤ ∑ a ∈ s, z a := by
      rw [← add_sum_erase _ _ hi]
      exact add_le_add le_rfl hsum
    have hz : 1 ≤ z i + z j := by
      apply le_of_mul_le_mul_left _ (by linarith : 0 < u+1)
      dsimp only [z]
      linarith [(neg_bound hu (hx j hj).1 (hx j hj).2 hg).2,
        mul_nonneg (show 0 ≤ u+1 by linarith) hp]
    have hh := hz.trans hle
    unfold z at hh
    rw [sum_add_distrib] at hh
    linarith [le_abs_self ((∑ i ∈ s, x i)-1)]
  push Not at hn
  exact (neg_nonpos.mpr (abs_nonneg _)).trans (sum_nonneg hn)

def clipped (u x : ℝ) := min 1 ((u+1)*x)
def excess (u x : ℝ) := min (1/u) ((u+1)*x-clipped u x)

lemma split_price {u x : ℝ} (hu : 2 ≤ u) (hx : 0 ≤ x) (hb : (u+1)*x ≤ u) :
    let c := clipped u x
    let e := excess u x
    0 ≤ c ∧ c ≤ 1 ∧ c+e ≤ (u+1)*x ∧ (c ≠ 1 → e = 0) ∧
    (u+1)*wsept_slot_correction u x = c*(1-c)+u*e^2-e+((u+1)*x-(c+e)) := by
  have up : 0 < u := by linarith
  dsimp only [clipped,excess,wsept_slot_correction]
  split_ifs with h h'
  · rw [min_eq_right h,sub_self,min_eq_right (by positivity : (0:ℝ) ≤ 1/u)]
    exact ⟨by positivity,h,by linarith,fun _ => rfl,by ring⟩
  · have a : (u+1)*x - 1 ≤ 1/u := by
      rw [le_div_iff₀ up]
      nlinarith [mul_le_mul_of_nonneg_right h' (show 0 ≤ u+1 by linarith)]
    rw [min_eq_left (le_of_not_ge h),min_eq_right a]
    exact ⟨by norm_num, le_rfl, by linarith, by simp, by ring⟩
  · have a : 1/u ≤ (u+1)*x - 1 := by
      rw [div_le_iff₀ up]
      nlinarith [mul_le_mul_of_nonneg_right (le_of_not_ge h') (show 0 ≤ u+1 by linarith)]
    rw [min_eq_left (le_of_not_ge h),min_eq_left a,max_eq_left (by linarith)]
    exact ⟨by norm_num, le_rfl, by linarith, by simp, by field_simp; ring⟩

lemma clamp_variance (A E C : ℝ) (hp : 0 ≤ C) (h : A*(1-A) ≤ C) :
    -|E-A| ≤ C + E^2 - E := by
  rcases le_total E 0 with hE | hE
  · nlinarith [abs_nonneg (E-A)]
  rcases le_total 1 E with hE' | hE'
  · nlinarith [abs_nonneg (E-A)]
  rcases le_total A 0 with hA | hA
  · nlinarith [le_abs_self (E-A)]
  rcases le_total 1 A with hA' | hA'
  · nlinarith [neg_le_abs (E-A)]
  rcases le_total E A with ha | ha
  · nlinarith [neg_le_abs (E-A)]
  · nlinarith [le_abs_self (E-A)]

end
end SlotBound

theorem wsept_slot_correction_lower (u : ℕ) (hu : 2 ≤ u) {ι : Type}
    (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    -|(∑ i ∈ s, x i) - 1| ≤ ∑ i ∈ s, wsept_slot_correction u (x i) := by
  classical
  have hu' : (2:ℝ) ≤ u := by exact_mod_cast hu
  by_cases h : ∃ i ∈ s, (u:ℝ) < (u+1)*x i
  · exact SlotBound.with_tail hu' s x hx h
  push Not at h
  let v : ℝ := u+1
  have vp : 0 < v := by unfold v; positivity
  let c := fun i => SlotBound.clipped u (x i)
  let e := fun i => SlotBound.excess u (x i)
  have hsplt := fun i hi => SlotBound.split_price hu' (hx i hi).1 (h i hi)
  have hc : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ 1 := fun i hi => ⟨(hsplt i hi).1,(hsplt i hi).2.1⟩
  let C := ∑ i ∈ s, c i
  let E := ∑ i ∈ s, e i
  let S := ∑ i ∈ s, x i
  let Z := ∑ i ∈ s, c i * (1-c i)
  have zp : 0 ≤ Z := Finset.sum_nonneg fun i hi =>
    mul_nonneg (hc i hi).1 (sub_nonneg.mpr (hc i hi).2)
  have hmass : C+E ≤ v*S := by
    unfold C E S
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => (hsplt i hi).2.2.1
  have heq : v * (∑ i ∈ s, wsept_slot_correction u (x i)) =
      Z + u * (∑ i ∈ s, (e i)^2) - E + (v*S-(C+E)) := by
    unfold C E S Z
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => (hsplt i hi).2.2.2.2
  apply le_of_mul_le_mul_left _ vp
  rw [heq,mul_neg,← abs_of_pos vp,← abs_mul]
  rw [abs_of_pos vp]
  change -|v*(S-1)| ≤ _
  let t := s.filter fun i => c i = 1
  by_cases ht : t.card ≤ u
  · have cs : E^2 ≤ (u : ℝ) * (∑ i ∈ s, (e i)^2) := by
      have et : E = ∑ i ∈ t, e i := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i hi hn
        exact (hsplt i hi).2.2.2.1 fun eq => hn (Finset.mem_filter.mpr ⟨hi,eq⟩)
      rw [et]
      exact (sq_sum_le_card_mul_sum_sq (s:=t) (f:=e)).trans
        (mul_le_mul (by exact_mod_cast ht)
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity))
          (by positivity) (by positivity))
    have hv := wsept_rounding_variance s c hc (u+1 : ℤ)
    push_cast at hv
    have hi := SlotBound.clamp_variance (v-C) E Z zp hv
    have hd : |E-(v-C)| ≤ |v*(S-1)| + (v*S-(C+E)) := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self (v*(S-1)), neg_le_abs (v*(S-1))]
    linarith only [hi,hd,cs]
  · have cv : v ≤ C := by
      have ht' : u+1 ≤ t.card := by omega
      have eq : ∑ i ∈ t, c i = (t.card : ℝ) := by
        rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2 : ∀ i ∈ t, c i = 1)]
        simp
      have cv' : v ≤ (t.card : ℝ) := by unfold v; exact_mod_cast ht'
      rw [← eq] at cv'
      exact cv'.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi _ => (hc i hi).1))
    have hsq : 0 ≤ (u : ℝ) * (∑ i ∈ s, (e i)^2) := by positivity
    have ep : 0 ≤ E := by
      apply Finset.sum_nonneg
      intro i _
      exact le_min (by positivity) (sub_nonneg.mpr (min_le_right _ _))
    linarith [le_abs_self (v*(S-1))]
