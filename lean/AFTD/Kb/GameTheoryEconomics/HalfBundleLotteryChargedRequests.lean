import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneExceptionSharp
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact

/-!
# half_bundle_lottery_charged_requests

Topic: fair_division   Node: 86566bc69197

Provenance: original. Related work: OP-4146. Compare arXiv:2612.31277, Lemma 3.1. Extends the one-exception matching argument to arbitrary designated requests in all rows.

For at least two agents with positive entitlements summing to one, nonnegative monotone subadditive valuations and a prescribed probability distribution on requests per agent, take any positive number of goods. Designate any family of requests for each agent. For each agent and each good, the probability that the request belongs to that family or contains that good is at most the entitlement. Every nonempty request of positive probability outside the designated family must contain a good worth at least half its value to that agent. Then a lottery at rate 6/7 preserves every request probability and assigns disjoint subsets of the requests with conditional probability at least 6/7 of meeting half the request value for each positive-mass request.
-/

noncomputable section
namespace HalfMixtures
open Finset HalfMenus
set_option maxHeartbeats 1800000
variable {n m : ℕ} {I : Type} [Fintype I]

lemma mixture (v : Fin n → Price m) (p : I → Fin n → Price m) (w : I → ℝ) (c : ℝ)
    (hw : w ∈ Lottery ℝ I) (h : ∀ j, half_bundle_lottery v (p j) c) :
    half_bundle_lottery v (fun i S => ∑ j, w j * p j i S) c := by
  classical
  choose Ω inst q B A hq ha hd hp using h
  letI : ∀ j, Fintype (Ω j) := inst
  let Q (x : Σ j, Ω j) := w x.1 * q x.1 x.2
  refine ⟨Σ j, Ω j,inferInstance,Q,fun x => B x.1 x.2,fun x => A x.1 x.2,
    ⟨fun x => mul_nonneg (hw.1 _) ((hq x.1).1 _),?_⟩,
    fun x => ha x.1 x.2,fun x => hd x.1 x.2,?_⟩
  · change (∑ x, Q x) = 1
    rw [Fintype.sum_sigma]
    simp only [Q,← mul_sum,fun j => (hq j).2,mul_one,hw.2]
  intro i S
  constructor
  · rw [Fintype.sum_sigma]
    refine sum_congr rfl fun j _ => ?_
    rw [← (hp j i S).1,mul_sum]
    simp [Q,mul_ite]
  · rw [Fintype.sum_sigma,mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_left_comm]
    have hx := mul_le_mul_of_nonneg_left (hp j i S).2 (hw.1 j)
    simpa only [Q,mul_sum,mul_ite,mul_zero] using hx

def blend (p r : Price m) (z : ℝ) : Price m := fun S => (1-z)*p S + z*r S

def load (p : Price m) (e : Fin m) := ∑ S, if e ∈ S then p S else 0

lemma load_unit {p : Price m} (hp : p ∈ Lottery ℝ (Bundle m)) (e : Fin m) :
    load p e ≤ 1 := by
  rw [← hp.2]
  exact sum_le_sum fun S _ => by split; exact le_rfl; exact hp.1 _

lemma blended {p r : Price m} {d z : ℝ} (hp : p ∈ Lottery ℝ (Bundle m))
    (hr : r ∈ Lottery ℝ (Bundle m)) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hl : ∀ e, load p e ≤ d) :
    blend p r z ∈ Lottery ℝ (Bundle m) ∧ ∀ e, load (blend p r z) e ≤ d+z*(1-d) := by
  refine ⟨⟨fun S => add_nonneg (mul_nonneg (sub_nonneg.mpr hz') (hp.1 S))
    (mul_nonneg hz (hr.1 S)),?_⟩,?_⟩
  · change (∑ S, blend p r z S) = 1
    simp [blend,sum_add_distrib,← mul_sum,hp.2,hr.2]
  intro e
  have he : load (blend p r z) e = (1-z)*load p e + z*load r e := by
    unfold load
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    by_cases h : e ∈ S <;> simp [h,blend]
  linarith only [he,mul_le_mul_of_nonneg_left (hl e) (sub_nonneg.mpr hz'),
    mul_le_mul_of_nonneg_left (load_unit hr e) hz]

lemma concentration (z d : Fin n → ℝ) (hn : 0 < n)
    (hz : ∀ i, 0 ≤ z i) (hd : ∀ i, 0 ≤ d i) (hd' : ∀ i, d i < 1)
    (hs : (∑ i, (d i + z i * (1-d i))) ≤ 1) :
    ∃ (w t : Fin n → ℝ), w ∈ Lottery ℝ (Fin n) ∧ (∀ i, w i * t i = z i) ∧
      (∀ i, 0 ≤ t i) ∧ (∀ i, t i ≤ 1) ∧
      ∀ i, (∑ k, d k) + t i * (1-d i) ≤ 1 := by
  let a := fun i => z i * (1 - d i)
  let C := ∑ i, a i
  have h (i) : 0 ≤ a i := mul_nonneg (hz i) (sub_nonneg.mpr (hd' i).le)
  have hc : 0 ≤ C := sum_nonneg (fun i _ => h i)
  have H : (∑ k, d k) + C ≤ 1 := by rw [sum_add_distrib] at hs; exact hs
  let t := fun i => C / (1-d i)
  have ht (i) : t i * (1-d i) = C :=
    div_mul_cancel₀ _ (sub_pos.mpr (hd' i)).ne'
  have h1 (i) : t i ≤ 1 := by
    have hi := single_le_sum (f:=d) (fun i _ => hd i) (mem_univ i)
    unfold t
    rw [div_le_iff₀ (sub_pos.mpr (hd' i))]
    linarith
  have ht0 (i) : 0 ≤ t i := div_nonneg hc (sub_nonneg.mpr (hd' i).le)
  have hsum (i) : (∑ k, d k) + t i * (1-d i) ≤ 1 := by rw [ht]; exact H
  rcases hc.eq_or_lt with hC|hC
  · let j : Fin n := ⟨0,hn⟩
    refine ⟨fun i => if i=j then 1 else 0,t,⟨?_,?_⟩,?_,ht0,h1,hsum⟩
    · intro i; by_cases h : i=j <;> simp [h]
    · simp
    intro i
    have hi : a i ≤ C := single_le_sum (f:=a) (fun i _ => h i) (mem_univ i)
    have hz0 : z i = 0 := (mul_eq_zero.mp (le_antisymm (hi.trans hC.ge) (h i))).resolve_right
      (sub_pos.mpr (hd' i)).ne'
    simp [t,← hC,hz0]
  refine ⟨fun i => a i / C,t,⟨fun i => div_nonneg (h i) hc,?_⟩,?_,ht0,h1,hsum⟩
  · simp only [← sum_div]
    exact div_self hC.ne'
  intro i
  have he := sub_pos.mpr (hd' i)
  unfold a t
  field_simp
end HalfMixtures
end

noncomputable section
namespace HalfMixtures
open Finset HalfMenus
set_option maxHeartbeats 2200000
variable {n m : ℕ}

lemma reduction (v p r : Fin n → Price m) (d z : Fin n → ℝ)
    (hn : 0 < n)
    (hv : ∀ i, is_monotone_valuation (v i) ∧ ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (hp : ∀ i, p i ∈ Lottery ℝ (Bundle m)) (hr : ∀ i, r i ∈ Lottery ℝ (Bundle m))
    (hl : ∀ i e, load (p i) e ≤ d i)
    (ha : ∀ i S, 0 < p i S → S ≠ ∅ → ∃ e ∈ S, v i S ≤ 2 * v i {e})
    (hz : ∀ i, 0 ≤ z i) (hd : ∀ i, 0 ≤ d i) (hd' : ∀ i, d i < 1)
    (hs : (∑ i, (d i + z i * (1-d i))) ≤ 1) :
    half_bundle_lottery v (fun i => blend (p i) (r i) (z i)) (6/7) := by
  classical
  obtain ⟨w,t,hw,hwt,ht,ht',hc⟩ := concentration z d hn hz hd hd' hs
  let P (j i : Fin n) := if i=j then blend (p i) (r i) (t i) else p i
  have hP (j) : half_bundle_lottery v (P j) (6/7) := by
    let b := d j + t j * (1-d j)
    have hb : 0 ≤ b := add_nonneg (hd j) (mul_nonneg (ht j) (sub_nonneg.mpr (hd' j).le))
    have hb' := blended (hp j) (hr j) (ht j) (ht' j) (hl j)
    apply half_bundle_lottery_one_exception_sharp j b v (P j) hb hv
    · intro i
      by_cases h : i = j
      · subst i; simpa [P] using hb'.1
      simpa [P,h] using hp i
    · intro e
      simpa only [P,if_pos rfl,load] using hb'.2 e
    · intro e
      refine le_trans (b:=∑ i : {i // i ≠ j}, d i.val) (sum_le_sum ?_) ?_
      · intro i _
        simpa only [P,if_neg i.property,load] using hl i.val e
      have hh := hc j
      rw [Fintype.sum_eq_add_sum_subtype_ne d j] at hh
      unfold b
      linarith
    · intro i hij
      simpa [P,hij] using ha i
  have he : (fun i S => ∑ j, w j * P j i S) = fun i => blend (p i) (r i) (z i) := by
    funext i S
    have hh (j) : w j * P j i S = w j * p i S +
        if i=j then w i*t i*(r i S-p i S) else 0 := by
      by_cases h : i=j
      · subst j; simp [P,blend]; ring
      simp [P,h]
    simp only [hh,sum_add_distrib,← sum_mul,hw.2,sum_ite_eq,mem_univ,ite_true,hwt,blend]
    ring
  rw [← he]
  exact mixture v P w _ hw hP
end HalfMixtures
end

noncomputable section
namespace HalfMixtures
open Finset HalfMenus
set_option maxHeartbeats 2400000
variable {m : ℕ}

lemma normalize (v p : Price m) (H : Finset (Bundle m)) (b : ℝ)
    (hm : 0 < m) (hb : b < 1) (hp : p ∈ Lottery ℝ (Bundle m))
    (hc : ∀ e, (∑ S, if S ∈ H ∨ e ∈ S then p S else 0) ≤ b)
    (ha : ∀ S, S ∉ H → 0 < p S → S ≠ ∅ → ∃ e ∈ S, v S ≤ 2*v {e}) :
    ∃ (q r : Price m) (d z : ℝ), q ∈ Lottery ℝ (Bundle m) ∧
      r ∈ Lottery ℝ (Bundle m) ∧ (∀ e, load q e ≤ d) ∧
      (∀ S, 0 < q S → S ≠ ∅ → ∃ e ∈ S, v S ≤ 2*v {e}) ∧
      0 ≤ z ∧ 0 ≤ d ∧ d < 1 ∧ d + z*(1-d) = b ∧ blend q r z = p := by
  classical
  let x := fun S => if S ∈ H then p S else 0
  let y := fun S => if S ∈ H then 0 else p S
  let z := ∑ S, x S
  have hx (S) : 0 ≤ x S := by unfold x; split; exact hp.1 _; exact le_rfl
  have hy (S) : 0 ≤ y S := by unfold y; split; exact le_rfl; exact hp.1 _
  have hxy (S) : x S + y S = p S := by unfold x y; split <;> simp
  have hz : 0 ≤ z := sum_nonneg fun S _ => hx S
  have hload (e : Fin m) : load y e ≤ b-z := by
    rw [le_sub_iff_add_le]
    unfold load z
    rw [← sum_add_distrib]
    refine le_trans (sum_le_sum ?_) (hc e)
    intro S _
    unfold y x
    by_cases h : S ∈ H <;> by_cases he : e ∈ S <;> simp [he,h]
  have hzb : 0 ≤ b-z := by
    refine le_trans ?_ (hload ⟨0,hm⟩)
    exact sum_nonneg fun S _ => by split; exact hy S; exact le_rfl
  have hz' : 0 < 1-z := by linarith
  let q := fun S => y S / (1-z)
  let r := fun S => if z=0 then p S else x S/z
  let d := (b-z)/(1-z)
  have hi : (∑ S, y S) = 1-z := by
    have hh : z + (∑ S, y S) = 1 := by
      unfold z
      rw [← sum_add_distrib]
      simpa only [hxy] using (show ∑ S, (x S + y S) = 1 by simp only [hxy,hp.2])
    linarith
  have hr (S) : z*r S = x S := by
    unfold r
    split
    · rename_i h
      have ht : x S ≤ z := single_le_sum (f:=x) (fun T _ => hx T) (mem_univ S)
      rw [h,zero_mul]
      exact le_antisymm (hx S) (ht.trans h.le)
    · rename_i h
      field_simp
  refine ⟨q,r,d,z,⟨fun S => div_nonneg (hy S) hz'.le,?_⟩,⟨?_,?_⟩,?_,?_,hz,
    div_nonneg hzb hz'.le,?_,?_,?_⟩
  · change ∑ S, y S/(1-z) = 1
    rw [← sum_div,hi,div_self hz'.ne']
  · intro S
    unfold r
    split
    · exact hp.1 _
    exact div_nonneg (hx _) hz
  · change ∑ S, r S = 1
    by_cases h : z=0
    · simp [r,h,hp.2]
    simp only [r,if_neg h,← sum_div]
    exact div_self h
  · intro e
    have hh : load q e = load y e / (1-z) := by
      unfold load q
      rw [sum_div]
      apply sum_congr rfl
      intro S _
      split <;> simp
    rw [hh]
    exact div_le_div_of_nonneg_right (hload e) hz'.le
  · intro S hs hn
    by_cases h : S ∈ H
    · simp [q,y,h] at hs
    apply ha S h _ hn
    rw [show q S = p S/(1-z) by simp [q,y,h],lt_div_iff₀ hz',zero_mul] at hs
    exact hs
  · unfold d
    rw [div_lt_iff₀ hz']
    linarith
  · unfold d
    field_simp
    ring
  · funext S
    unfold blend q
    rw [hr,mul_div_cancel₀ _ hz'.ne',add_comm,hxy]
end HalfMixtures
end

open Finset
set_option maxHeartbeats 2400000

theorem half_bundle_lottery_charged_requests
    {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m) (b : Fin n → ℝ)
    (v p : Fin n → Finset (Fin m) → ℝ) (H : Fin n → Finset (Finset (Fin m)))
    (hb : ∀ i, 0 < b i) (hs : (∑ i, b i) = 1)
    (hv : ∀ i, is_monotone_valuation (v i) ∧ ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (hp : ∀ i, p i ∈ Lottery ℝ (Finset (Fin m)))
    (hl : ∀ i e, (∑ S, if S ∈ H i ∨ e ∈ S then p i S else 0) ≤ b i)
    (ha : ∀ i S, S ∉ H i → 0 < p i S → S ≠ ∅ → ∃ e ∈ S, v i S ≤ 2 * v i {e}) :
    half_bundle_lottery v p (6/7) := by
  classical
  have hb' (i) : b i < 1 := by
    have hpos : 0 < ∑ j : {j // j ≠ i}, b j.val := by
      have hne : ∃ j : Fin n, j ≠ i := by
        by_cases hi : i.val = 0
        · exact ⟨⟨1,by omega⟩,by intro h; have := congrArg Fin.val h; simp [hi] at this⟩
        · exact ⟨⟨0,by omega⟩,fun h => hi (congrArg Fin.val h.symm)⟩
      obtain ⟨j,hj⟩ := hne
      exact sum_pos (fun k _ => hb k.val) ⟨⟨j,hj⟩,mem_univ _⟩
    have he := Fintype.sum_eq_add_sum_subtype_ne b i
    linarith
  choose q r d z hq hr hload ha' hz hd hd' he hmix using fun i =>
    HalfMixtures.normalize (v i) (p i) (H i) (b i) hm (hb' i) (hp i) (hl i) (ha i)
  have hh : (∑ i, (d i + z i * (1-d i))) ≤ 1 := by simp [he,hs]
  simpa only [hmix] using HalfMixtures.reduction v q r d z (by omega) hv hq hr hload ha' hz hd hd' hh
