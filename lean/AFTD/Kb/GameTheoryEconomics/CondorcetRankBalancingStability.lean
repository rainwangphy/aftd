import AFTD.Prelude

/-!
# condorcet_rank_balancing_stability

Topic: social_choice   Node: 3751b83556e8

Provenance: helper lemma. OP-4157, IN-2587. An adaptive alternative to the fixed fold for the four-seat election problem in https://hexagonmath.org/pdf/2611.00898v1. The shared-input obstruction and shifted rank model are described in state/campaigns/condorcet_four_tools/rank_transmission.md.

Take nonnegative matrices with the same row sums. Given target column sums of the same total, scale down each overfull column proportionally, keep the other entries, then fill the row and column deficits in proportion to their product. If both remaining masses are positive the total absolute entrywise difference of the outputs is at most four times that of the inputs.
-/

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 2400
noncomputable section
namespace RankBalance

variable {X I : Type} [Fintype X] [Fintype I]

def rate (u d : ℝ) := if d ≤ u then 1 else u/d

lemma basic {u d : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d) :
    0 ≤ rate u d ∧ rate u d ≤ 1 ∧ rate u d*d = min u d := by
  unfold rate
  split
  next h => simp [min_eq_right h]
  next h =>
    have p : 0 < d := hu.trans_lt (lt_of_not_ge h)
    exact ⟨div_nonneg hu hd,(div_le_one p).mpr (le_of_not_ge h),
      by rw [div_mul_cancel₀ _ p.ne',min_eq_left (le_of_not_ge h)]⟩

lemma ordered (p q : X → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hl : ∑ x, q x ≤ ∑ x, p x) :
    let a := rate u (∑ x, p x)
    let b := rate u (∑ x, q x)
    (∑ x, |a*p x-b*q x|) + |a*(∑ x, p x)-b*(∑ x, q x)| ≤
      2*∑ x, |p x-q x| := by
  intro a b
  obtain ⟨ha,la,ea⟩ := basic hu (sum_nonneg (s:=univ) fun x _ => hp x)
  obtain ⟨hb,lb,eb⟩ := basic hu (sum_nonneg (s:=univ) fun x _ => hq x)
  have le : a ≤ b := by
    unfold a b rate
    split
    next h => rw [if_pos (hl.trans h)]
    split
    · rename_i neg _
      exact (div_le_one (hu.trans_lt (lt_of_not_ge neg))).mpr (le_of_not_ge neg)
    next h => exact div_le_div_of_nonneg_left hu (hu.trans_lt (lt_of_not_ge h)) hl
  have pos : b*(∑ x, q x) ≤ a*(∑ x, p x) := by
    change a*(∑ x, p x)=_ at ea
    change b*(∑ x, q x)=_ at eb
    rw [ea,eb]
    exact min_le_min le_rfl hl
  have per (x) : |a*p x-b*q x| ≤ |p x-q x| + (b-a)*q x := by
    have v := (abs_mul a (p x-q x)).trans (congrArg (· * |p x-q x|) (abs_of_nonneg ha))
    have t : |a*(p x-q x)| ≤ |p x-q x| := v.le.trans
      (mul_le_of_le_one_left (abs_nonneg _) la)
    have s := abs_le.mp t
    exact abs_le.mpr ⟨by linarith,by linarith [mul_nonneg (sub_nonneg.mpr le) (hq x)]⟩
  have R := sum_le_sum (s:=univ) (fun x _ => per x)
  rw [sum_add_distrib,←mul_sum] at R
  have L : (∑ x, p x)-(∑ x, q x) ≤ ∑ x, |p x-q x| := by
    rw [←sum_sub_distrib]
    exact sum_le_sum fun x _ => le_abs_self _
  rw [abs_of_nonneg (sub_nonneg.mpr pos)]
  linarith [mul_le_of_le_one_left (sub_nonneg.mpr hl) la]

lemma column (p q : X → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    let a := rate u (∑ x, p x)
    let b := rate u (∑ x, q x)
    (∑ x, |a*p x-b*q x|) + |a*(∑ x, p x)-b*(∑ x, q x)| ≤
      2*∑ x, |p x-q x| := by
  rcases le_total (∑ x, q x) (∑ x, p x) with h|h
  · exact ordered p q u hu hp hq h
  intro a b
  have H := ordered q p u hu hq hp h
  change (∑ x, |b*q x-a*p x|) + |b*(∑ x, q x)-a*(∑ x, p x)| ≤
      2*∑ x, |q x-p x| at H
  simp_rw [abs_sub_comm (b*_ ) (a*_),abs_sub_comm (q _) (p _)] at H
  exact H

def takeMass (u : I → ℝ) (P : X → I → ℝ) (x : X) (i : I) :=
  rate (u i) (∑ y, P y i)*P x i
def gap (u : I → ℝ) (C : X → I → ℝ) (i : I) := u i - ∑ x, C x i
def need (w : X → ℝ) (C : X → I → ℝ) (x : X) := w x - ∑ i, C x i
def wt (u : I → ℝ) (C : X → I → ℝ) := ∑ i, gap u C i
def result (w : X → ℝ) (u : I → ℝ) (C : X → I → ℝ) (x : X) (i : I) :=
  C x i + need w C x*gap u C i/wt u C
def dist (A B : X → I → ℝ) := ∑ x, ∑ i, |A x i-B x i|

lemma clip (P Q : X → I → ℝ) (u : I → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hp : ∀ x i, 0 ≤ P x i) (hq : ∀ x i, 0 ≤ Q x i) :
    dist (takeMass u P) (takeMass u Q) +
      (∑ i, |gap u (takeMass u P) i-gap u (takeMass u Q) i|) ≤ 2*dist P Q := by
  unfold dist
  rw [sum_comm, sum_comm (f:=fun x i => |P x i-Q x i|),←sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  unfold gap takeMass
  rw [←mul_sum,←mul_sum,sub_sub_sub_cancel_left,abs_sub_comm]
  exact column (fun x => P x i) (fun x => Q x i) (u i) (hu i) (fun x => hp x i) (fun x => hq x i)

structure Matched (w : X → ℝ) (u : I → ℝ) (C : X → I → ℝ) : Prop where
  rows : ∀ x, 0 ≤ need w C x
  cols : ∀ i, 0 ≤ gap u C i
  eq : ∑ x, need w C x = wt u C
  live : 0 < wt u C

lemma matched (w : X → ℝ) (u : I → ℝ) (P : X → I → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hw : ∑ x, w x = ∑ i, u i)
    (hp : ∀ x i, 0 ≤ P x i) (h : ∀ x, ∑ i, P x i=w x)
    (live : 0 < wt u (takeMass u P)) : Matched w u (takeMass u P) := by
  refine ⟨?_,?_,?_,live⟩
  · intro x
    unfold need
    rw [←h x]
    refine sub_nonneg.mpr (sum_le_sum fun i _ => ?_)
    exact mul_le_of_le_one_left (hp x i)
      (basic (hu i) (sum_nonneg (s:=univ) fun y _ => hp y i)).2.1
  · intro i
    unfold gap takeMass
    rw [←mul_sum,(basic (hu i) (sum_nonneg (s:=univ) fun y _ => hp y i)).2.2]
    exact sub_nonneg.mpr (min_le_left _ _)
  · unfold need wt gap
    rw [sum_sub_distrib,sum_sub_distrib,hw,sum_comm]

lemma fill (w : X → ℝ) (u : I → ℝ) (C D : X → I → ℝ)
    (p : Matched w u C) (q : Matched w u D) :
    dist (result w u C) (result w u D) ≤
      2*(dist C D + ∑ i, |gap u C i-gap u D i|) := by
  let f := fun x => need w C x / wt u C
  let g := fun i => gap u D i / wt u D
  have hf (x) : 0 ≤ f x := div_nonneg (p.rows x) p.live.le
  have hg (i) : 0 ≤ g i := div_nonneg (q.cols i) q.live.le
  have sf : ∑ x, f x = 1 := by unfold f; rw [←sum_div,p.eq,div_self p.live.ne']
  have sg : ∑ i, g i = 1 := by
    unfold g
    rw [←sum_div]
    exact div_self q.live.ne'
  have e (x i) :
      result w u C x i - result w u D x i =
       C x i - D x i + f x*(gap u C i-gap u D i) +
       (need w C x-need w D x)*g i + (wt u D-wt u C)*f x*g i := by
    unfold result f g
    field_simp [p.live.ne',q.live.ne']
    ring
  have h (x i) : |result w u C x i - result w u D x i| ≤
      |C x i-D x i| + f x*|gap u C i-gap u D i| +
      |need w C x-need w D x| *g i + |wt u D-wt u C| *f x*g i := by
    rw [e]
    apply (abs_add_le _ _).trans
    apply add_le_add
    · apply (abs_add_le _ _).trans
      apply add_le_add
      · apply (abs_add_le _ _).trans
        rw [abs_mul,abs_of_nonneg (hf x)]
      · rw [abs_mul,abs_of_nonneg (hg i)]
    · rw [abs_mul,abs_mul,abs_of_nonneg (hf x),abs_of_nonneg (hg i)]
  have hr : (∑ x, |need w C x-need w D x|) ≤ dist C D := by
    refine sum_le_sum fun x _ => ?_
    unfold need
    rw [sub_sub_sub_cancel_left,abs_sub_comm,←sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have hw : |wt u D-wt u C| ≤ ∑ i, |gap u C i-gap u D i| := by
    unfold wt
    rw [abs_sub_comm,←sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  refine (sum_le_sum (s:=univ) (fun x _ => sum_le_sum (s:=univ) fun i _ => h x i)).trans ?_
  simp only [sum_add_distrib,←mul_sum,←sum_mul,sf,sg,mul_one,one_mul]
  unfold dist at *
  linarith only [hr,hw]
end RankBalance
end

theorem condorcet_rank_balancing_stability
    {X I : Type} [Fintype X] [Fintype I] (w : X → ℝ) (u : I → ℝ) (P Q : X → I → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hw : ∑ x, w x = ∑ i, u i)
    (hp : ∀ x i, 0 ≤ P x i) (hq : ∀ x i, 0 ≤ Q x i)
    (ep : ∀ x, ∑ i, P x i=w x) (eq : ∀ x, ∑ i, Q x i=w x) :
    let clip := fun (A : X → I → ℝ) x i =>
      (if (∑ y, A y i) ≤ u i then 1 else u i/(∑ y, A y i))*A x i
    let col := fun A i => u i - ∑ x, clip A x i
    let leftover := fun A => ∑ i, col A i
    let out := fun A x i => clip A x i + (w x - ∑ j, clip A x j)*col A i/leftover A
    0 < leftover P → 0 < leftover Q →
      (∑ x, ∑ i, |out P x i-out Q x i|) ≤ 4*(∑ x, ∑ i, |P x i-Q x i|) := by
  intro clip col leftover out l r
  have a := RankBalance.matched w u P hu hw hp ep l
  have b := RankBalance.matched w u Q hu hw hq eq r
  refine (RankBalance.fill w u _ _ a b).trans ?_
  change _ ≤ 4*RankBalance.dist P Q
  linarith only [RankBalance.clip P Q u hu hp hq]
