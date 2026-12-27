import AFTD.Prelude

/-!
# condorcet_rank_one_layer_ceiling

Topic: social_choice   Node: 7668a03a73eb

Provenance: original. Related work: OP-4157, IN-2651. Original obstruction to a proposed rank extension. This is part of the independent attempt on condorcet_dimension_le_four motivated by the opposition bounds in https://hexagonmath.org/pdf/2611.00898v1 and https://arxiv.org/abs/2506.22133. See state/campaigns/condorcet_four_tools/one_layer.md. Submitted at harvest IN-2926.

Let p be a probability mass function on a finite type. Given one draw s and a tuple t of four independent draws, let A(s,t), B(s,t) be nonnegative reals summing to at most one. Their averages over the five independent draws are .613 and .223. Write L(s), K(s) for their respective averages over t alone. The average over s,t of 1−A−B plus A times the product of L over the four components of t plus B times the product of L+K over those components is strictly below .4994.
-/

namespace RankLayer
noncomputable section
open Finset
set_option maxHeartbeats 1100000

abbrev Four (α : Type) := α × α × α × α

variable {α : Type} [Fintype α]

def E (p f : α → ℝ) := ∑ i, p i * f i
def four (f : α → ℝ) (t : Four α) :=
  f t.1 * f t.2.1 * f t.2.2.1 * f t.2.2.2
def excess (x : ℝ) := max (x-2/5) 0
def charge (k : α → ℝ) (t : Four α) :=
  excess (k t.1)+excess (k t.2.1)+excess (k t.2.2.1)+excess (k t.2.2.2)

lemma pos {p : α → ℝ} (hp : ∀ i, 0 ≤ p i) (t : Four α) : 0 ≤ four p t :=
  mul_nonneg (mul_nonneg (mul_nonneg (hp _) (hp _)) (hp _)) (hp _)

lemma mono {p f g : α → ℝ} (hp : ∀ i, 0 ≤ p i) (h : ∀ i, f i ≤ g i) :
    E p f ≤ E p g :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i))

lemma add (p f g : α → ℝ) : E p (fun i => f i + g i) = E p f + E p g := by
  simp only [E,mul_add,sum_add_distrib]
lemma sub (p f g : α → ℝ) : E p (fun i => f i - g i) = E p f - E p g := by
  simp only [E,mul_sub,sum_sub_distrib]
lemma scale (p : α → ℝ) (c : ℝ) (f : α → ℝ) :
    E p (fun i => c * f i) = c * E p f := by
  unfold E
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
lemma const {p : α → ℝ} (pt : (∑ i, p i)=1) (c : ℝ) :
    E p (fun _ => c) = c := by rw [E,← sum_mul,pt,one_mul]

lemma prodE (p a b c d : α → ℝ) :
    E (four p) (fun t => a t.1 * b t.2.1 * c t.2.2.1 * d t.2.2.2) =
    E p a * E p b * E p c * E p d := by
  rw [show E p a * E p b * E p c * E p d = E p d * E p c * E p b * E p a by ring]
  simp only [E,Fintype.sum_prod_type,four,sum_mul,mul_sum]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ =>
    sum_congr rfl (fun k _ => sum_congr rfl (fun l _ => ?_))))
  ring

lemma fourE (p f : α → ℝ) : E (four p) (four f) = (E p f)^4 := by
  rw [show E (four p) (four f) = _ from prodE p f f f f]
  ring

lemma fourTotal {p : α → ℝ} (pt : (∑ i, p i)=1) : (∑ t, four p t)=1 := by
  have h := fourE p (fun _ => 1)
  rw [const pt] at h
  simpa only [E,four,one_mul,mul_one,one_pow] using h

lemma chargeE {p : α → ℝ} (pt : (∑ i, p i)=1) (k : α → ℝ) :
    E (four p) (charge k) = 4*E p (fun s => excess (k s)) := by
  let o : α → ℝ := fun _ => 1
  let d := fun s => excess (k s)
  have ho : E p o=1 := const pt 1
  have a := prodE p d o o o
  have b := prodE p o d o o
  have c := prodE p o o d o
  have e := prodE p o o o d
  rw [ho] at a b c e
  simp only [o,d,mul_one,one_mul] at a b c e
  unfold charge
  rw [add,add,add,a,b,c,e]
  ring

lemma bump {u l k v w q d : ℝ} (uk : u=l+k) (lo : 0 ≤ l) (hi : u ≤ 1)
    (kn : 0 ≤ k) (vp : 0 ≤ v) (w1 : w ≤ 1) (qp : 0 ≤ q) (q1 : q ≤ 1) (dp : 0 ≤ d)
    (ind : w-v ≤ 1-q+d) :
    w*u-v*l ≤ 1-q*(3/5)+q*excess k+3/5*d := by
  have kp : 0 ≤ 1-k := by linarith
  have a := mul_le_mul_of_nonneg_left ind lo
  have b := mul_le_mul_of_nonneg_right w1 kn
  have c := mul_le_mul_of_nonneg_right (show l ≤ 1-k by linarith)
    (show 0 ≤ 1-q+d by linarith)
  have low : w*u-v*l ≤ 1-(1-k)*(q-d) := by
    rw [uk]
    linarith only [a,b,c]
  have ke : 0 ≤ excess k := le_max_right _ _
  by_cases h : d ≤ q
  · have z : 3/5-excess k ≤ 1-k := by
      unfold excess
      linarith [le_max_left (k-2/5) (0:ℝ)]
    linarith only [low,mul_le_mul_of_nonneg_right z (sub_nonneg.mpr h),
      mul_nonneg ke dp]
  have wu : w*u ≤ 1 := by
    exact (mul_le_of_le_one_left (show 0 ≤ u by linarith) w1).trans hi
  linarith only [wu,mul_nonneg vp lo,h,
    mul_nonneg qp ke]

lemma chance {l k : α → ℝ} (ls : ∀ i, 0 ≤ l i) (ks : ∀ i, 0 ≤ k i)
    (high : ∀ i, l i+k i ≤ 1) (t : Four α) :
    four (fun i => l i+k i) t - four l t ≤ 1-81/625+27/125*charge k t := by
  let u := fun i => l i+k i
  have up : ∀ i, 0 ≤ u i := fun i => add_nonneg (ls i) (ks i)
  have kp : ∀ i, 0 ≤ excess (k i) := fun _ => le_max_right _ _
  obtain ⟨i,j,a,b⟩ := t
  have h1 : u i-l i ≤ 1-3/5+excess (k i) := by
    unfold u excess
    linarith [le_max_left (k i-2/5) (0:ℝ)]
  have h2 := bump (u:=u j) rfl (ls j) (high j) (ks j) (ls i) (high i)
    (by norm_num : (0:ℝ)≤3/5) (by norm_num) (kp i) h1
  have u2 : u i * u j ≤ 1 := (mul_le_of_le_one_left (up _) (high i)).trans (high j)
  have h3 := bump (u:=u a) rfl (ls a) (high a) (ks a) (mul_nonneg (ls i) (ls j)) u2
    (by norm_num : (0:ℝ)≤3/5*(3/5)) (by norm_num)
    (show 0 ≤ 3/5*excess (k j)+3/5*excess (k i) from add_nonneg
      (mul_nonneg (by norm_num) (kp _)) (mul_nonneg (by norm_num) (kp _))) (by linarith only [h2])
  have u3 : u i * u j * u a ≤ 1 := (mul_le_of_le_one_left (up _) u2).trans (high a)
  have h4 := bump (u:=u b) rfl (ls b) (high b) (ks b)
    (mul_nonneg (mul_nonneg (ls i) (ls j)) (ls a)) u3
    (by norm_num : (0:ℝ)≤27/125) (by norm_num)
    (show 0 ≤ 9/25*(excess (k a)+excess (k j)+excess (k i)) from
      mul_nonneg (by norm_num) (add_nonneg (add_nonneg (kp _) (kp _)) (kp _)))
    (by linarith only [h3])
  change u i*u j*u a*u b-l i*l j*l a*l b ≤
    1-81/625+27/125*(excess (k i)+excess (k j)+excess (k a)+excess (k b))
  linarith only [h4]

def marg (p : α → ℝ) (A : α → Four α → ℝ) (s : α) := E (four p) (A s)

def credit (p : α → ℝ) (A B : α → Four α → ℝ) (s : α) (t : Four α) :=
  1-A s t-B s t + A s t*four (marg p A) t +
    B s t*four (fun i => marg p A i+marg p B i) t

lemma margBounds {p : α → ℝ} {A B : α → Four α → ℝ}
    (hp : ∀ i, 0 ≤ p i) (pt : (∑ i, p i)=1)
    (law : ∀ s t, 0 ≤ A s t ∧ 0 ≤ B s t ∧ A s t+B s t ≤ 1) (s : α) :
    0 ≤ marg p A s ∧ 0 ≤ marg p B s ∧ marg p A s + marg p B s ≤ 1 := by
  have z := const (fourTotal pt) 0
  have o := const (fourTotal pt) 1
  unfold marg
  refine ⟨z.ge.trans (mono (pos hp) fun t => (law s t).1),
    z.ge.trans (mono (pos hp) fun t => (law s t).2.1),?_⟩
  rw [← add]
  exact (mono (pos hp) (fun t => (law s t).2.2)).trans o.le

lemma conditional {p : α → ℝ} {A B : α → Four α → ℝ}
    (hp : ∀ i, 0 ≤ p i) (pt : (∑ i, p i)=1)
    (law : ∀ s t, 0 ≤ A s t ∧ 0 ≤ B s t ∧ A s t+B s t ≤ 1)
    (x : E p (marg p A)=613/1000) (y : E p (marg p B)=223/1000) (s : α) :
    E (four p) (credit p A B s) ≤
    1-marg p A s+(613/1000)^4-81/625*marg p B s+
      108/125*E p (fun i => excess (marg p B i))-544/625*excess (marg p B s) := by
  let l := marg p A
  let k := marg p B
  let u := fun i => l i+k i
  have mb := margBounds hp pt law
  have lp : ∀ i, 0 ≤ l i := fun i => (mb i).1
  have kp : ∀ i, 0 ≤ k i := fun i => (mb i).2.1
  have h : ∀ i, l i+k i ≤ 1 := fun i => (mb i).2.2
  have he : E p u = 836/1000 := by
    rw [show u = (fun i => marg p A i + marg p B i) by rfl, add,x,y]
    norm_num
  by_cases big : 2/5 ≤ k s
  · have v : E (four p) (credit p A B s) ≤
        E (four p) (fun t => 1-A s t-B s t + four u t) := by
      apply mono (pos hp)
      intro t
      have up : ∀ i, l i ≤ u i := fun i => le_add_of_nonneg_right (kp i)
      have lu : four l t ≤ four u t := by
        unfold four
        exact mul_le_mul (mul_le_mul (mul_le_mul (up _) (up _) (lp _) ((lp _).trans (up _)))
          (up _) (lp _) (mul_nonneg ((lp _).trans (up _)) ((lp _).trans (up _))))
          (up _) (lp _) (mul_nonneg (mul_nonneg ((lp _).trans (up _)) ((lp _).trans (up _)))
            ((lp _).trans (up _)))
      have c := mul_le_mul_of_nonneg_left lu (law s t).1
      have d := mul_le_of_le_one_left (pos (fun i => (lp i).trans (up i)) t) (law s t).2.2
      change 1-A s t-B s t + A s t*four l t+B s t*four u t ≤ _
      linarith only [c,d]
    rw [add,sub,sub,const (fourTotal pt),fourE,he] at v
    have d : 0 ≤ E p (fun i => excess (k i)) :=
      sum_nonneg (fun i _ => mul_nonneg (hp i) (le_max_right _ _))
    change E (four p) (credit p A B s) ≤
      1-l s+(613/1000)^4-81/625*k s+108/125*E p (fun i => excess (k i))-544/625*excess (k s)
    rw [show excess (k s) = k s-2/5 from max_eq_left (sub_nonneg.mpr big)]
    change E (four p) (credit p A B s) ≤ 1-l s-k s+(836/1000)^4 at v
    linarith only [v,d]
  have v : E (four p) (credit p A B s) ≤
        E (four p) (fun t => 1-A s t + four l t -81/625*B s t + 27/125*charge k t) := by
    apply mono (pos hp)
    intro t
    have c := mul_le_mul_of_nonneg_left (chance lp kp h t) (law s t).2.1
    have d := mul_le_of_le_one_left (pos lp t) (law s t).2.2
    have e : 0 ≤ charge k t := add_nonneg (add_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
    have f := mul_le_of_le_one_left e (show B s t ≤ 1 by linarith [(law s t).1,(law s t).2.2])
    change B s t*(four u t-four l t) ≤ B s t*(1-81/625+27/125*charge k t) at c
    change 1-A s t-B s t + A s t*four l t+B s t*four u t ≤ _
    linarith only [c,d,f]
  rw [add,sub,add,sub,const (fourTotal pt),fourE,scale,scale,chargeE pt] at v
  change E (four p) (credit p A B s) ≤
    1-l s+(613/1000)^4-81/625*k s+108/125*E p (fun i => excess (k i))-544/625*excess (k s)
  rw [show excess (k s) = 0 from max_eq_right (sub_nonpos.mpr (le_of_not_ge big))]
  change E (four p) (credit p A B s) ≤
    1-l s + (E p (marg p A))^4-81/625*k s+27/125*(4*E p (fun i => excess (k i))) at v
  rw [x] at v
  linarith only [v]

end
end RankLayer

theorem condorcet_rank_one_layer_ceiling {α : Type} [Fintype α] (p : α → ℝ)
    (A B : α → RankLayer.Four α → ℝ)
    (hp : ∀ i, 0 ≤ p i) (pt : (∑ i, p i)=1)
    (law : ∀ s t, 0 ≤ A s t ∧ 0 ≤ B s t ∧ A s t+B s t ≤ 1)
    (x : RankLayer.E p (RankLayer.marg p A)=613/1000) (y : RankLayer.E p (RankLayer.marg p B)=223/1000) :
    RankLayer.E p (RankLayer.marg p (RankLayer.credit p A B)) < 2497/5000 := by
  have v := RankLayer.mono hp (RankLayer.conditional hp pt law x y)
  rw [RankLayer.sub,RankLayer.add,RankLayer.sub,RankLayer.add,RankLayer.sub,
    RankLayer.const pt,RankLayer.const pt,RankLayer.scale,RankLayer.const pt,
    RankLayer.scale,x,y] at v
  have d : 0 ≤ RankLayer.E p (fun i => RankLayer.excess (RankLayer.marg p B i)) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (le_max_right _ _))
  unfold RankLayer.marg at *
  linarith only [v,d]
