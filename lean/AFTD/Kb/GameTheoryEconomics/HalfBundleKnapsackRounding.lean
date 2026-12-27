import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundleBalancedBins
import AFTD.Kb.GameTheoryEconomics.HalfBundleKnapsackExtreme

/-!
# half_bundle_knapsack_rounding

Topic: fair_division   Node: c5fbb42acb5f

Provenance: helper lemma. Helper in the OP-4146 campaign on sharp conditional half-bundle lotteries, IN-2954.

On a finite set let sizes h be positive and at most one, rewards w nonnegative, and fractions x between zero and one with sum of hx at most one. There is a subset of total modified size strictly below one, using h/(1+h), whose reward is at least six sevenths of the sum of wx.
-/

noncomputable section
namespace HalfFill
open Finset
set_option maxHeartbeats 1600000

lemma square_budget (p : ℕ) (L H : ℝ) (hp : 0 < p) (hl : 0 ≤ L) (h : 0 ≤ H) (h' : H ≤ 1) :
    0 ≤ 6*p*(1+H)*L^2 + (p:ℝ)^2*H*(1+H)*(1+L) + 6*(1-L) - 7*p*H := by
  rcases show p = 1 ∨ p = 2 ∨ 3 ≤ p by omega with rfl|rfl|hp'
  · norm_num
    rcases le_total H (1/2) with a|a
    · nlinarith only [a,sq_nonneg (L-1/2),sq_nonneg H,
        mul_nonneg h (sq_nonneg L),mul_nonneg (mul_nonneg h (show 0 ≤ 1+H by positivity)) hl]
    nlinarith only [h',sq_nonneg (L-1/3),sq_nonneg (H-1),
      mul_nonneg (show 0 ≤ H-1/2 by linarith) (sq_nonneg L),
      mul_nonneg (mul_nonneg h (show 0 ≤ 1+H by positivity)) hl]
  · norm_num
    nlinarith only [h',hl,sq_nonneg (2*(1-H)-3*L),sq_nonneg L,
      mul_nonneg (sq_nonneg (1-H)) hl, mul_nonneg h (sq_nonneg L)]
  · have hp3 : (3:ℝ) ≤ p := by exact_mod_cast hp'
    nlinarith only [sq_nonneg ((p:ℝ)*H-2),sq_nonneg (6*L-1),
      mul_nonneg (show 0 ≤ (p:ℝ)-3 by linarith) (sq_nonneg L),
      mul_nonneg (show 0 ≤ (p:ℝ)-3 by linarith) (show 0 ≤ (p:ℝ)*H by positivity),
      show 0 ≤ (p:ℝ)*H*L^2 by positivity,show 0 ≤ (p:ℝ)^2*H*(1+H)*L by positivity]

lemma min_charge {p : ℕ} {L H : ℝ} (hp : 0 < p) (hl : 0 ≤ L) (h : 0 < H) (h' : H ≤ 1) :
    (1-L-p/6*H)*(1+L-(1/(1+H))/p) ≤ 1/(1+H) := by
  have h1 : 0 < (p:ℝ) := by positivity
  have h2 : 0 < 1+H := by positivity
  field_simp
  linarith only [square_budget p L H hp hl h.le h']

variable {I : Type} {k : ℕ}

def part (F : Finset I) (f : I → Fin k) (t : I → ℝ) (j : Fin k) :=
  ∑ i ∈ F with f i = j, t i

lemma total (F : Finset I) (f : I → Fin k) (t : I → ℝ) :
    ∑ j, part F f t j = ∑ i ∈ F, t i := by
  unfold part
  simp only [sum_filter]
  rw [sum_comm]
  simp

def load (x : ℝ) := x/(1+x)

lemma load_spec {x : ℝ} (hx : 0 < x) : 0 < load x ∧ load x < x ∧ x = (1+x)*load x := by
  unfold load
  exact ⟨by positivity,div_lt_self hx (by linarith), (mul_div_cancel₀ _ (by positivity)).symm⟩

lemma bin_charge (Q : Finset I) (h : I → ℝ) (L x q : ℝ) (hl : 0 ≤ L)
    (hpos : ∀ i ∈ Q, 0 < h i)
    (hx : x = ∑ i ∈ Q, load (h i))
    (hh : ∀ i ∈ Q, x ≤ L + load (h i)) :
    (1+L)*x - q^2 ≤ (1+L-q)^2 * ∑ i ∈ Q, h i := by
  have hy : 0 ≤ ∑ i ∈ Q, h i := sum_nonneg fun i hi => (hpos i hi).le
  have base : x ≤ (1+L-x) * ∑ i ∈ Q, h i := by
    rw [mul_sum]
    refine hx.le.trans (sum_le_sum fun i hi => ?_)
    have hh' := hpos i hi
    nlinarith only [(load_spec hh').2.2, mul_le_mul_of_nonneg_right (hh i hi) hh'.le]
  have ha : 0 < 1 + L - x := by
    by_contra! hn
    linarith only [hl,hn,base,mul_nonpos_of_nonpos_of_nonneg hn hy]
  apply le_of_mul_le_mul_left _ ha
  linarith only [mul_le_mul_of_nonneg_left base (sq_nonneg (1+L-q)),
    mul_nonneg (show 0 ≤ 1+L by positivity) (sq_nonneg (x-q))]

lemma bins_fit (F : Finset I) (h : I → ℝ) (f : I → Fin k)
    (hpos : ∀ i ∈ F, 0 < h i)
    (hbal : ∀ i ∈ F, ∀ j : Fin k,
      part F f (fun a => load (h a)) (f i) ≤ part F f (fun a => load (h a)) j + load (h i))
    (H : ℝ) (hh : 0 < H) (hu : H ≤ 1)
    (hs : (∑ i ∈ F, h i) + ((k:ℝ)-1)/6*H < 1) (j : Fin k) :
    (∑ l ∈ univ.erase j, part F f (fun a => load (h a)) l) < 1/(1+H) := by
  let B := univ.erase j
  let t := fun i => load (h i)
  let L := part F f t j
  let R := 1/(1+H)
  have hr : 0 < R := by unfold R; positivity
  have hcard : (B.card : ℝ) = (k:ℝ) - 1 := by
    unfold B
    rw [card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin,Nat.cast_sub (show 1 ≤ k from lt_of_le_of_lt (Nat.zero_le _) j.isLt),Nat.cast_one]
  by_cases hem : B = ∅
  · change (∑ l ∈ B, part F f t l) < R
    simpa [hem] using hr
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hem)
  have hp' : 1 ≤ (B.card : ℝ) := by exact_mod_cast hp
  have hl : 0 ≤ L := sum_nonneg fun a ha =>
    (load_spec (hpos a (mem_filter.mp ha).1)).1.le
  have hL : L ≤ part F f h j := sum_le_sum fun a ha =>
    (load_spec (hpos a (mem_filter.mp ha).1)).2.1.le
  let q := R/B.card
  have he : (B.card:ℝ)*q = R := mul_div_cancel₀ _ (by positivity)
  have hd : 0 < 1+L-q := by
    have hr' : R < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hq : q ≤ R := div_le_self hr.le hp'
    linarith
  have hrow : (∑ l ∈ B, part F f h l) < 1-L-(B.card:ℝ)/6*H := by
    have ht : (∑ l ∈ B, part F f h l) + part F f h j = ∑ i ∈ F, h i :=
      (sum_erase_add _ _ (mem_univ j)).trans (total F f h)
    rw [hcard]
    linarith
  have ht : ∀ l ∈ B, (1+L)*part F f t l - q^2 ≤ (1+L-q)^2*part F f h l := by
    intro l _
    apply bin_charge (F.filter fun a => f a = l) h L _ q hl
      (fun i hi => hpos i (mem_filter.mp hi).1) rfl
    intro i hi
    obtain ⟨hia,hil⟩ := mem_filter.mp hi
    subst l
    exact hbal i hia j
  have tt := sum_le_sum ht
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,← mul_sum] at tt
  have hb : (1-L-(B.card:ℝ)/6*H)*(1+L-q) ≤ R := min_charge hp hl hh hu
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+L by positivity)
  change (1+L)*(∑ l ∈ B, part F f t l) < (1+L)*R
  linarith only [tt,mul_lt_mul_of_pos_left hrow (pow_pos hd 2),
    mul_le_mul_of_nonneg_right hb hd.le,congrArg (fun z => z*q) he]
end HalfFill
end

namespace HalfFill
open Finset
variable {I : Type}
set_option maxHeartbeats 1800000

lemma full (F : Finset I) (h : I → ℝ)
    (hh : ∀ i ∈ F, 0 < h i) (hs : ∑ i ∈ F, h i ≤ 1) :
    (∑ i ∈ F, load (h i)) < 1 := by
  rcases F.eq_empty_or_nonempty with e|e
  · simp [e]
  exact lt_of_lt_of_le (sum_lt_sum_of_nonempty e (fun i hi => (load_spec (hh i hi)).2.1)) hs

lemma replace (F : Finset I) (h w : I → ℝ) (u : I) (a W : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (_hu : u ∉ F) (hh : ∀ i ∈ F, 0 < h i)
    (hu' : 0 < h u) (hu1 : h u ≤ 1)
    (hb : (∑ i ∈ F, h i) + h u*a ≤ 1) (hw : 0 ≤ w u)
    (cap : (∑ i ∈ F, w i) ≤ W)
    (bound : ∀ G ⊆ F, (∑ i ∈ G, load (h i)) < 1/(1+h u) →
      (∑ i ∈ G, w i) + w u ≤ W) :
    6 * ((∑ i ∈ F, w i) + w u * a) ≤ 7*W := by
  classical
  let k := ⌈6*a⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hkla : 6*a ≤ (k:ℝ) := Nat.le_ceil _
  have hkub : (k:ℝ)-1 < 6*a := by
    have ht : (k:ℝ) < 6*a+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  let t := fun i => load (h i)
  obtain ⟨f,hf⟩ := half_bundle_balanced_bins F t k hk
    (fun i hi => (load_spec (hh i hi)).1.le)
  have hb' : (∑ i ∈ F, h i) + ((k:ℝ)-1)/6 * h u < 1 := by
    linarith only [hb,mul_lt_mul_of_pos_right hkub hu']
  obtain ⟨j,_,hj⟩ := exists_min_image univ (part F f w) ⟨⟨0,hk⟩,mem_univ _⟩
  have hj' : (k:ℝ)*part F f w j ≤ ∑ i ∈ F, w i := by
    have x := sum_le_sum (s:=univ) hj
    simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,total] using x
  let G := F.filter (fun i => f i ≠ j)
  have eq (v : I → ℝ) : (∑ i ∈ G, v i) + part F f v j = ∑ i ∈ F, v i := by
    unfold G part
    rw [add_comm]
    exact sum_filter_add_sum_filter_not _ (fun i => f i = j) _
  have hfit : (∑ i ∈ G, load (h i)) < 1/(1+h u) := by
    have x := bins_fit F h f hh hf (h u) hu' hu1 hb' j
    have he : (∑ l ∈ univ.erase j, part F f t l) + part F f t j = ∑ i ∈ F, t i :=
      (sum_erase_add _ _ (mem_univ j)).trans (total F f t)
    have ht := eq t
    change (∑ i ∈ G, t i) < 1/(1+h u)
    exact (add_right_cancel (ht.trans he.symm)).trans_lt x
  have hcost := bound G (filter_subset _ _) hfit
  have hgap : 6*a*(w u) ≤ W + 6*(W-(∑ i ∈ F, w i)) := by
    have hk6 : (k:ℝ) ≤ 6 := by
      have hk6 : k ≤ 6 := Nat.ceil_le.mpr (by push_cast; linarith)
      exact_mod_cast hk6
    have h0 : 0 ≤ (k:ℝ) := by positivity
    linarith only [hj',cap,mul_le_mul_of_nonneg_left hcost h0,
      congrArg (fun r => (k:ℝ)*r) (eq w),mul_le_mul_of_nonneg_right hkla hw,
      mul_le_mul_of_nonneg_right hk6 (sub_nonneg.mpr cap)]
  linarith only [hgap]
end HalfFill

open Finset HalfFill
set_option maxHeartbeats 2000000

theorem half_bundle_knapsack_rounding
    {I : Type} (R : Finset I) (h w x : I → ℝ)
    (hh : ∀ i ∈ R, 0 < h i ∧ h i ≤ 1) (hw : ∀ i ∈ R, 0 ≤ w i)
    (hx : ∀ i ∈ R, 0 ≤ x i ∧ x i ≤ 1)
    (hc : (∑ i ∈ R, h i * x i) ≤ 1) :
    ∃ G ⊆ R, (∑ i ∈ G, h i / (1 + h i)) < 1 ∧
      6/7 * (∑ i ∈ R, w i * x i) ≤ ∑ i ∈ G, w i := by
  classical
  obtain ⟨y,hy,hc',hw',hn⟩ := half_bundle_knapsack_extreme R h w x
    (fun i hi => (hh i hi).1) hx hc
  let ok := R.powerset.filter fun G => (∑ i ∈ G, load (h i)) < 1
  have h0 : ∅ ∈ ok := by simp [ok]
  obtain ⟨G,hG,hmax⟩ := exists_max_image ok (fun G => ∑ i ∈ G, w i) ⟨∅,h0⟩
  obtain ⟨hs,hg⟩ := mem_filter.mp hG
  refine ⟨G,mem_powerset.mp hs,hg,?_⟩
  let W := ∑ i ∈ G, w i
  have W0 : 0 ≤ W := by simpa [W] using hmax ∅ h0
  let F := R.filter fun i => y i = 1
  have hF : F ⊆ R := filter_subset _ _
  let A := R.filter fun i => 0 < y i ∧ y i < 1
  have hA : A ⊆ R := filter_subset _ _
  have eq (v : I → ℝ) :
      (∑ i ∈ R, v i*y i) = (∑ i ∈ F, v i) + (∑ i ∈ A, v i*y i) := by
    unfold F A
    rw [sum_filter,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rcases (hy i hi).1.eq_or_lt with h0'|h0'
    · simp [← h0']
    rcases (hy i hi).2.eq_or_lt with h1|h1
    · simp [h1]
    simp [h0',h1,h1.ne]
  rw [eq h] at hc'
  rw [eq w] at hw'
  have hpos (i) (hi : i ∈ F) := (hh i (hF hi)).1
  have hf : (∑ i ∈ F, h i) ≤ 1 := by
    have hn0 : 0 ≤ ∑ i ∈ A, h i*y i := sum_nonneg fun i hi =>
      mul_nonneg (hh i (hA hi)).1.le (hy i (hA hi)).1
    linarith
  have cap : (∑ i ∈ F, w i) ≤ W :=
    hmax F (mem_filter.mpr ⟨mem_powerset.mpr hF, HalfFill.full F h hpos hf⟩)
  rcases A.eq_empty_or_nonempty with he|⟨i,hi⟩
  · rw [he,sum_empty] at hw'
    change _ ≤ W
    linarith
  have hei : A = {i} := eq_singleton_iff_unique_mem.mpr
    ⟨hi,fun _ hj => card_le_one.mp hn _ hj _ hi⟩
  rw [hei,sum_singleton] at hc' hw'
  obtain ⟨hi',hip,hil⟩ := mem_filter.mp hi
  have hif : i ∉ F := fun h1 => hil.ne (mem_filter.mp h1).2
  have hin := (hh i hi').1
  have pay : ∀ D ⊆ F, (∑ j ∈ D, load (h j)) < 1/(1+h i) →
      (∑ j ∈ D, w j) + w i ≤ W := by
    intro D hd hfit
    have hf : i ∉ D := fun h0 => hif (hd h0)
    have hd' : (∑ j ∈ insert i D, load (h j)) < 1 := by
      rw [sum_insert hf]
      have e : load (h i) + 1/(1+h i) = 1 := by
        unfold load
        rw [← add_div,add_comm (h i),div_self (by positivity)]
      linarith
    have ht := hmax _ (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hi' (hd.trans hF)),hd'⟩)
    rw [sum_insert hf,add_comm] at ht
    exact ht
  have hfinal := HalfFill.replace F h w i (y i) W hip hil.le hif hpos hin
    (hh i hi').2 hc' (hw i hi') cap pay
  change _ ≤ W
  linarith only [hw',hfinal]
