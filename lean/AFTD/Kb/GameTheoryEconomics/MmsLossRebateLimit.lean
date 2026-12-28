import AFTD.Prelude

/-!
# mms_loss_rebate_limit

Topic: fair_division   Node: 28cc01833693

Provenance: helper lemma. IN-3127, OP-4106. Obstruction to reaching mms_half_winners_seven_ninths via the local loss rebate of mms_half_winners_thirty_one_sixtieths even with any number of simultaneous labels. Compare mms_two_label_bid_limit, which instead allows free holding and tests uniform independent rival pairs. See state/campaigns/subadditive_half_mms_two_fold/loss.md.

For each pair (a,r) equal to (1/3,11/20), (4,3/4) or (5,7/9), let the rival levels 1 through 768 have prices (1+a)j/(768+aj). Their average is strictly below r. Let I be any finite label set and let the rival levels at those labels have uniform marginals on a finite probability space with any dependence. For any nonnegative bid vector x of total cost C let F be the probability of bidding strictly above at least one rival price. Then F minus C plus a/(1+a) times C times the probability of losing is at most zero.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

namespace MmsWall
open Finset
noncomputable section
open scoped Classical

def price (a t : ℝ) := (1+a)*t / (768 + a*t)

lemma tangent {a u t : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (ht : 0 ≤ t) :
    price a t ≤ price a u + (768*(1+a)/(768+a*u)^2)*(t-u) := by
  unfold price
  have x : 0 < 768 + a*t := by positivity
  have y : 0 < 768 + a*u := by positivity
  field_simp
  nlinarith only [show 0 ≤ 768*a*(t-u)^2 by positivity]

def center (i : ℕ) : ℝ := (64:ℝ)*i + 65/2

lemma block {a : ℝ} (ha : 0 ≤ a) (i : ℕ) :
    (∑ j ∈ range 64, price a ((64*i+j:ℕ)+1:ℝ)) ≤ 64 * price a (center i) := by
  let m := center i
  let d := 768*(1+a)/(768+a*m)^2
  have h := sum_le_sum (s:=range 64) (fun j _ =>
    tangent ha (show 0 ≤ m by unfold m center; positivity)
      (show 0 ≤ ((64*i+j:ℕ):ℝ)+1 by positivity))
  refine h.trans (le_of_eq ?_)
  change ∑ j ∈ range 64, (price a m + d * (((64*i+j:ℕ):ℝ)+1-m)) = _
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,Nat.cast_add,sum_const,
    card_range,nsmul_eq_mul]
  unfold m center
  have z : (∑ j ∈ range 64, (j:ℝ)) = 2016 := by rw [← Nat.cast_sum,sum_range_id]; norm_num
  simp only [z]
  push_cast
  ring

lemma total {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (∑ j ∈ range (64*n), price a ((j:ℝ)+1)) ≤
    64 * ∑ i ∈ range n, price a (center i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add,sum_range_succ (f:=fun i => price a (center i)),mul_add]
    exact add_le_add ih (block ha n)

lemma mean {a r : ℝ}
    (h : (a = 1/3 ∧ r = 11/20) ∨ (a = 4 ∧ r = 3/4) ∨ (a = 5 ∧ r = 7/9)) :
    (∑ j ∈ range 768, price a ((j:ℝ)+1))/768 < r := by
  have ha : 0 ≤ a := by rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  apply (div_lt_iff₀ (by norm_num : (0:ℝ) < 768)).mpr
  apply lt_of_le_of_lt (total ha 12)
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [sum_range_succ,price,center]

lemma cap {I Ω : Type} [Fintype I] [Fintype Ω]
    (a : ℝ) (ha : 0 ≤ a)
    (w : Ω → ℝ) (w0 : ∀ ω, 0 ≤ w ω) (w1 : ∑ ω, w ω = 1)
    (Y : Ω → I → ℕ) (top : ∀ ω i, Y ω i ≤ 768)
    (law : ∀ i k, k ≤ 768 → (∑ ω, if Y ω i ≤ k then w ω else 0) = (k:ℝ)/768)
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) :
    let C := ∑ i, x i
    let F := ∑ ω, if ∃ i, price a (Y ω i) < x i then w ω else 0
    F - C + a/(1+a)*C*(1-F) ≤ 0 := by
  classical
  intro C F
  have le : F ≤ 1 := by
    refine le_trans ?_ w1.le
    refine sum_le_sum fun ω _ => ?_
    split <;> simp [w0]
  have f0 : 0 ≤ F := sum_nonneg fun ω _ => by split <;> simp [w0]
  have pos : 0 < 1+a := by positivity
  suffices main : (1+a-a*C)*F ≤ C by
    field_simp
    linarith only [main]
  by_cases h : 1 ≤ C
  · exact (mul_le_of_le_one_left f0 (by nlinarith only [h,ha])).trans (le.trans h)
  have p : 0 ≤ 1+a-a*C := by nlinarith only [ha,not_le.mp h]
  have one (i : I) :
      (1+a-a*C) * (∑ ω, if price a (Y ω i) < x i then w ω else 0) ≤ x i := by
    let A := univ.filter fun ω => price a (Y ω i) < x i
    by_cases empty : A.Nonempty
    swap
    · rw [← sum_filter,show (univ.filter fun ω => price a (Y ω i) < x i) = ∅ from
        not_nonempty_iff_eq_empty.mp empty,sum_empty,mul_zero]
      exact hx i
    obtain ⟨z,hz,best⟩ := exists_max_image A (fun ω => Y ω i) empty
    let k := Y z i
    have q : price a k ≤ x i := (mem_filter.mp hz).2.le
    have bound : (∑ ω, if price a (Y ω i) < x i then w ω else 0) ≤ (k:ℝ)/768 := by
      rw [← law i k (top z i)]
      refine sum_le_sum fun ω _ => ?_
      by_cases hv : price a (Y ω i) < x i
      · have hit : Y ω i ≤ k := best ω (mem_filter.mpr ⟨mem_univ _,hv⟩)
        simp [hv,hit]
      rw [if_neg hv]
      split <;> simp [w0]
    refine (mul_le_mul_of_nonneg_left bound p).trans ?_
    have g : x i ≤ C := single_le_sum (s:=univ) (f:=x) (fun j _ => hx j) (mem_univ _)
    unfold price at q
    have t := (div_le_iff₀ (by positivity : 0 < 768+a*(k:ℝ))).mp q
    linarith only [t,mul_le_mul_of_nonneg_left g (show 0 ≤ a*(k:ℝ) by positivity)]
  have union : F ≤ ∑ i, ∑ ω, if price a (Y ω i) < x i then w ω else 0 := by
    rw [sum_comm]
    refine sum_le_sum fun ω _ => ?_
    have nn : ∀ i ∈ (univ : Finset I), 0 ≤ if price a (Y ω i) < x i then w ω else 0 :=
      fun i _ => by split <;> simp [w0]
    split
    · next h =>
      obtain ⟨i,hi⟩ := h
      simpa only [if_pos hi] using single_le_sum nn (mem_univ i)
    exact sum_nonneg nn
  refine (mul_le_mul_of_nonneg_left union p).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i _ => one i

end
end MmsWall

open scoped Classical

theorem mms_loss_rebate_limit (a r : ℝ)
    (h : (a = 1/3 ∧ r = 11/20) ∨ (a = 4 ∧ r = 3/4) ∨ (a = 5 ∧ r = 7/9)) :
    let P (t : ℝ) := (1+a)*t / (768 + a*t)
    ((∑ j ∈ Finset.range 768, P ((j:ℝ)+1))/768 < r) ∧
    ∀ (I Ω : Type) [Fintype I] [Fintype Ω] (w : Ω → ℝ), (∀ ω, 0 ≤ w ω) → (∑ ω, w ω) = 1 →
      ∀ Y : Ω → I → ℕ, (∀ ω i, Y ω i ≤ 768) →
      (∀ i k, k ≤ 768 → (∑ ω, if Y ω i ≤ k then w ω else 0) = (k:ℝ)/768) →
      ∀ x : I → ℝ, (∀ i, 0 ≤ x i) →
        let C := ∑ i, x i
        let F := ∑ ω, if ∃ i, P (Y ω i) < x i then w ω else 0
        F - C + a/(1+a)*C*(1-F) ≤ 0 := by
  have ha : 0 ≤ a := by rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  exact ⟨MmsWall.mean h,fun _ _ _ _ => MmsWall.cap a ha⟩
