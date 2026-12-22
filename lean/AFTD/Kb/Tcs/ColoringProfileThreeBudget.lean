import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileLongObstruction
import AFTD.Kb.Tcs.ColoringProfileFactorDual
import AFTD.Kb.Tcs.G

/-!
# coloring_profile_three_budget

Topic: information   Node: ac6e1feae608

Provenance: helper lemma. Toward the dense factor bound for OP-3937, arXiv:2612.27023, Conjecture VII.14.

For three rows of size at least three, the strict shared-letter budget holds under the core inequalities if any symbol belongs to exactly two rows.
-/

set_option maxHeartbeats 3000000
namespace ColoringThree

lemma radius {c : ℕ} (hc : 3 ≤ c) {z : ℝ} (hz : 0 < z) (hcz : c*z < 1)
    (hcore : ∀ j : ℕ, j < c → (j:ℝ)*z ≤ (1-((c:ℝ)-j)*z)^3) :
    (c:ℝ)*z < 5/8 := by
  by_contra! h
  let j := c/5+1
  have hj : j < c := by unfold j; omega
  have h1 : (c:ℝ) < 5*j := by exact_mod_cast (show c < 5*j by unfold j; omega)
  have h2 : 5*(j:ℝ) ≤ 2*c := by exact_mod_cast (show 5*j ≤ 2*c by unfold j; omega)
  have hc0 : 0 < (c:ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hjc : (j:ℝ) < c := by exact_mod_cast hj
  let u := 5/8/(c:ℝ)
  have hu : u ≤ z := (div_le_iff₀ hc0).mpr (by linarith)
  have hcu : (c:ℝ)*u=5/8 := mul_div_cancel₀ _ hc0.ne'
  have hu0 : 0 < u := by unfold u; positivity
  let v := j*u-1/8
  have hv : 0 < v := by unfold v; linarith only [hcu,mul_lt_mul_of_pos_right h1 hu0]
  have hv' : v ≤ 1/8 := by unfold v; linarith only [hcu,mul_le_mul_of_nonneg_right h2 hu0.le]
  have hq : 0 ≤ 1-((c:ℝ)-j)*z := by linarith only [hcz,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hz.le]
  have hq' : 1-((c:ℝ)-j)*z ≤ 1/2+v := by
    unfold v
    linarith only [hcu,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hjc.le)]
  have hb := (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg j)).trans
    ((hcore j hj).trans (pow_le_pow_left₀ hq hq' 3))
  have e : v+1/8=j*u := by unfold v; ring
  have h3 : 0 < 1/4-3/2*v-v^2 := by
    linarith only [pow_le_pow_left₀ hv.le hv' 2,hv']
  linarith only [hb,e,mul_pos hv h3]

end ColoringThree

open Finset in
theorem coloring_profile_three_prices {q : ℕ} {ι : Type} [DecidableEq ι]
    (A : Finset (Fin q)) (B : Fin q → Finset ι) (F : Finset ι)
    (hcard : F.card = 3)
    (hf : ∀ x ∈ A, B x ⊆ F) (hb : ∀ x ∈ A, 2 ≤ (B x).card)
    (hp : ∃ x ∈ A, (B x).card < 3) {s z : ℝ} (hz : 0 < z) (hs : 3/8 < s) :
    let R (i : ι) := ((A.filter (fun y => i ∈ B y)).card : ℝ)*z
    let d (i : ι) := s+R i
    (∀ i ∈ F, R i ≤ d i ^3) →
    (∑ x ∈ A, z/(∏ i ∈ B x, d i)) < 1 := by
  intro R d hcore
  have hR (i) : 0 ≤ R i := by unfold R; positivity
  have hd (i) : 0 < d i := by unfold d; linarith [hR i]
  let g (i) := (R i)⁻¹
  have hcol (x) (hx : x ∈ A) :
      3*(z/∏ i ∈ B x, d i) ≤ ∑ i ∈ B x, z*g i ∧
      ((B x).card < 3 → 3*(z/∏ i ∈ B x, d i) < ∑ i ∈ B x, z*g i) := by
    have hbx := hb x hx
    have hbn : (B x).Nonempty := card_pos.mp (by omega)
    have hbp : (0 : ℝ) < (B x).card := by exact_mod_cast card_pos.mpr hbn
    have hbt : (B x).card ≤ 3 := (card_le_card (hf x hx)).trans hcard.le
    have hslope (i) (hi : i ∈ B x) :
        3*((d i)^(B x).card)⁻¹ ≤ (B x).card*g i ∧
        ((B x).card < 3 → 3*((d i)^(B x).card)⁻¹ < (B x).card*g i) := by
      have hr : 0 < R i := mul_pos
        (by exact_mod_cast (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hi⟩⟩ :
          0 < (A.filter (fun y => i ∈ B y)).card)) hz
      have hq := hd i
      unfold g
      rcases hbt.eq_or_lt with e|e
      · rw [e]
        push_cast
        exact ⟨mul_le_mul_of_nonneg_left (inv_anti₀ hr (hcore i (hf x hx hi))) (by norm_num),
          fun h => h.elim⟩
      have e' : (B x).card=2 := by omega
      have h : 3*R i < 2*(d i)^2 := by
        unfold d; linarith only [hs,sq_nonneg (s+R i-3/4)]
      have hl : 3*((d i)^(B x).card)⁻¹ < (B x).card*(R i)⁻¹ := by
        rw [e']
        push_cast
        field_simp
        linarith only [h]
      exact ⟨hl.le,fun _ => hl⟩
    have h1 := ColoringLong.prod_le_avg_pow (B x) d hbn (fun i _ => hd i)
    rw [prod_inv_distrib] at h1
    have h2 := sum_le_sum (s:=B x) fun i hi => (hslope i hi).1
    rw [← mul_sum,← mul_sum] at h2
    rw [← mul_sum,div_eq_mul_inv]
    constructor
    · apply le_of_mul_le_mul_left _ hbp
      linarith only [mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 3 by norm_num)).trans h2) hz.le]
    intro hlt
    have h3 := sum_lt_sum_of_nonempty hbn fun i hi => (hslope i hi).2 hlt
    rw [← mul_sum,← mul_sum] at h3
    apply lt_of_mul_lt_mul_left _ hbp.le
    linarith only [mul_lt_mul_of_pos_left
      ((mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 3 by norm_num)).trans_lt h3) hz]
  obtain ⟨x,hx,hx'⟩ := hp
  have hall := sum_lt_sum (s:=A) (fun y hy => (hcol y hy).1) ⟨x,hx,(hcol x hx).2 hx'⟩
  simp only [← mul_sum] at hall
  have hcharge := ColoringFactor.charge A B F hf z g
  rw [← mul_sum] at hcharge
  rw [hcharge] at hall
  have h1 : (∑ i ∈ F, R i*g i) ≤ ∑ _i ∈ F, (1:ℝ) := by
    apply sum_le_sum
    intro i _
    unfold g
    rcases eq_or_ne (R i) 0 with he|he
    · simp [he]
    exact (mul_inv_cancel₀ he).le
  rw [sum_const,nsmul_eq_mul,hcard] at h1
  push_cast at h1
  change 3*_ < ∑ i ∈ F, R i*g i at hall
  linarith only [hall,h1]

set_option maxHeartbeats 2500000
open Finset

theorem coloring_profile_three_budget
    {t c q : ℕ} {F : Finset (Finset (Fin q))} {z : ℝ}
    (ht : t = 3) (hsize : ∀ I ∈ F, I.card = c) (hcard : F.card = t)
    (hz : 0 < z) (hcz : c*z < 1)
    (hcore : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1 - ((c : ℝ)-x)*z)^t)
    (hc : 3 ≤ c)
    (hproper : ∃ x : Fin q, 2 ≤ (F.filter (fun I => x ∈ I)).card ∧
        (F.filter (fun I => x ∈ I)).card < t) :
    let B (x : Fin q) := F.filter (fun I => x ∈ I)
    let L := univ.filter (fun x => 2 ≤ (B x).card)
    let S := univ \ L
    let p (x : Fin q) := z / ∏ I ∈ B x, (1 - ((S ∩ I).card : ℝ)*z)
    (∑ x ∈ L, p x * (let d := ∑ y ∈ L \ (B x).biUnion id, p y
                     if d = 0 then 1 else (1-Real.exp (-d))/d)) < 1 := by
  classical
  subst t
  intro B L S p
  let d (I : Finset (Fin q)) := 1-((S ∩ I).card : ℝ)*z
  let s := 1-(c : ℝ)*z
  have hs : 0 < s := sub_pos.mpr hcz
  let X (I) := ((L.filter (fun x => I ∈ B x)).card : ℝ)*z
  have hx (I) (hi : I ∈ F) : X I = ((L ∩ I).card : ℝ)*z := by
    have h : L.filter (fun x => I ∈ B x) = L ∩ I := by ext x; simp [B,hi]
    unfold X
    rw [h]
  have hd (I) (hi : I ∈ F) : s+X I = d I := by
    have he : S ∩ I = I \ L := by ext x; simp [S,and_comm]
    have h : ((L ∩ I).card : ℝ)+(S ∩ I).card = c := by
      rw [he,inter_comm L]
      exact_mod_cast (card_inter_add_card_sdiff I L).trans (hsize I hi)
    rw [hx I hi]
    unfold s d
    linarith only [congrArg (fun x : ℝ => x*z) h]
  have hsub (x) : B x ⊆ F := filter_subset ..
  have hp : ∃ x ∈ L, (B x).card < 3 := by
    obtain ⟨x,hx,hx'⟩ := hproper
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,hx'⟩

  have hr : 3/8 < s := by
    unfold s
    linarith only [ColoringThree.radius hc hz hcz hcore]
  have hh (I) (hi : I ∈ F) : X I ≤ (s+X I)^3 := by
    rw [hx I hi]
    have hle : (L ∩ I).card ≤ c := (card_le_card inter_subset_right).trans (hsize I hi).le
    rcases hle.eq_or_lt with h|h
    · rw [h]
      unfold s
      rw [sub_add_cancel,one_pow]
      exact hcz.le
    rw [show s+((L ∩ I).card:ℝ)*z=1-((c:ℝ)-(L ∩ I).card)*z by unfold s; ring]
    exact hcore _ h
  have hP (x : Fin q) : 0 ≤ p x := div_nonneg hz.le (prod_nonneg fun i hi => by
    change 0 ≤ d i
    rw [← hd i (hsub x hi)]
    unfold X
    positivity)
  have hprice := coloring_profile_three_prices L B F hcard (fun x _ => hsub x)
    (fun x h => (mem_filter.mp h).2) hp hz hr hh
  refine lt_of_le_of_lt (sum_le_sum ?_) hprice
  intro x h
  let D := ∑ y ∈ L \ (B x).biUnion id, p y
  have hD : 0 ≤ D := sum_nonneg fun y _ => hP y
  have h1 : (if D = 0 then 1 else (1-Real.exp (-D))/D) ≤ 1 := by
    split
    · exact le_rfl
    next hd0 =>
      exact (div_le_iff₀ (hD.lt_of_ne (Ne.symm hd0))).mpr
        (by linarith only [Real.add_one_le_exp (-D)])
  refine (mul_le_of_le_one_right (hP x) h1).trans (le_of_eq ?_)
  change z/(∏ i ∈ B x, d i) = z/(∏ i ∈ B x, (s+X i))
  rw [show (∏ i ∈ B x, (s+X i)) = (∏ i ∈ B x, d i) from
    prod_congr rfl fun i hi => hd i (hsub x hi)]
