import AFTD.Prelude

/-!
# condorcet_rank_log_envelope

Topic: social_choice   Node: fbede38d7aae

Provenance: helper lemma. OP-4157, IN-2670. Independent rank-gate approach to condorcet_dimension_le_four. See state/campaigns/condorcet_four_tools/conjugate.md. Background on opposition in https://hexagonmath.org/pdf/2611.00898v1 and https://arxiv.org/abs/2506.22133.

For real lists g,a,l,x on the first n indices, let 0<g i≤1, l i>0 and 0<x i≤1/g i. Suppose every nonzero real t<1 satisfies (RankConjugate.force n g a l t − t/(1−t)) t < 0. For 1 plus the sum of a i times (x i−1) positive, RankConjugate.phi of this quantity is at most the sum of l i times RankConjugate.phi (x i). Here phi(u)=u−1−log u and the force sums a i times (1/max(g i,1−t*a i/l i)−1).
-/

namespace RankConjugate

noncomputable def phi (x : ℝ) := x-1-Real.log x
noncomputable def dual (t : ℝ) := -t-Real.log (1-t)
noncomputable def pick (g a l t : ℝ) := 1 / max g (1-t*a/l)
noncomputable def reward (a l t u : ℝ) := t*(a*(u-1)) - l*phi u
noncomputable def opt (g a l t : ℝ) := reward a l t (pick g a l t)

lemma support {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    phi u + (1-1/u)*(x-u) ≤ phi x := by
  have H := Real.log_le_sub_one_of_pos (div_pos hx hu)
  rw [Real.log_div hx.ne' hu.ne'] at H
  have T : 1/u*(x-u)=x/u-1 := by field_simp
  unfold phi
  rw [sub_mul, T]
  linarith only [H]

lemma dual_support {s t : ℝ} (hs : s < 1) (ht : t < 1) :
    dual s + (t-s)*(s/(1-s)) ≤ dual t := by
  have P := sub_pos.mpr hs
  have H := support (sub_pos.mpr ht) P
  have T : (1-1/(1-s)) * (1-t-(1-s))=(t-s)*(s/(1-s)) := by field_simp; ring
  rw [T] at H
  unfold phi at H
  unfold dual
  linarith only [H]

lemma pick_pos {g : ℝ} (hg : 0 < g) (a l t : ℝ) : 0 < pick g a l t :=
  one_div_pos.mpr (hg.trans_le (le_max_left _ _))

lemma optimal {g a l t x : ℝ} (hg : 0 < g) (hl : 0 < l) (hx : 0 < x) (ux : x ≤ 1/g) :
    reward a l t x ≤ opt g a l t := by
  let u := pick g a l t
  have hu : 0 < u := pick_pos hg a l t
  have K : 1/u=max g (1-t*a/l) := by simp [u,pick]
  have A : (t*a-l*(1-1/u))*(x-u) ≤ 0 := by
    rw [K]
    rcases le_total (1-t*a/l) g with h|h
    · rw [max_eq_left h]
      have W : u=1/g := by simp [u,pick,max_eq_left h]
      have J : l*(1-g) ≤ t*a := (le_div_iff₀' hl).mp (by linarith only [h])
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr J)
        (sub_nonpos.mpr (ux.trans_eq W.symm))
    · rw [max_eq_right h]
      have J : t*a-l*(1-(1-t*a/l))=0 := by field_simp; ring
      rw [J,zero_mul]
  change reward a l t x ≤ reward a l t u
  unfold reward
  linarith only [A,mul_le_mul_of_nonneg_left (support hx hu) hl.le]

lemma jump {g a l : ℝ} (hg : 0 < g) (hl : 0 < l) (s t : ℝ) :
    opt g a l t - opt g a l s ≤ (t-s)*(a*(pick g a l t-1)) := by
  have K : pick g a l t ≤ 1/g := one_div_le_one_div_of_le hg (le_max_left _ _)
  have H := optimal (a:=a) (t:=s) hg hl (pick_pos hg a l t) K
  change reward a l t (pick g a l t) - opt g a l s ≤ _
  unfold reward at H ⊢
  linarith only [H]

lemma shift {t z : ℝ} (ht : t < 1) (neg : (z-t/(1-t))*t < 0) :
    ∃ s : ℝ, (min 0 t ≤ s ∧ s ≤ max 0 t) ∧ (t-s)*(z-s/(1-s)) < 0 := by
  have C : ContinuousAt (fun s : ℝ => (z-s/(1-s))*t) t := by
    have h := (sub_pos.mpr ht).ne'
    fun_prop
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp (C.eventually (gt_mem_nhds neg))
  rcases lt_trichotomy 0 t with h|h|h
  · let d := min t ε / 2
    have hd : 0 < d := by unfold d; positivity
    have dt : d ≤ t := by unfold d; linarith only [min_le_left t ε,h]
    have de : d < ε := by unfold d; linarith only [min_le_right t ε,hε]
    have A : (z-(t-d)/(1-(t-d)))*t < 0 :=
      he (y:=t-d) (by rw [Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hd]; exact de)
    refine ⟨t-d,by rw [min_eq_left h.le,max_eq_right h.le]; constructor <;> linarith,?_⟩
    exact mul_neg_of_pos_of_neg (by linarith) (neg_of_mul_neg_left A h.le)
  · rw [← h,mul_zero] at neg
    exact (lt_irrefl _ neg).elim
  · let d := min (-t) ε / 2
    have hd : 0 < d := by exact div_pos (lt_min (by linarith) hε) (by norm_num)
    have dt : d ≤ -t := by unfold d; linarith only [min_le_left (-t) ε,h]
    have de : d < ε := by unfold d; linarith only [min_le_right (-t) ε,hε]
    have A : (z-(t+d)/(1-(t+d)))*t < 0 :=
      he (y:=t+d) (by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos hd]; exact de)
    refine ⟨t+d,by rw [min_eq_right h.le,max_eq_left h.le]; constructor <;> linarith,?_⟩
    exact mul_neg_of_neg_of_pos (by linarith) (pos_of_mul_neg_left A h.le)

end RankConjugate

open Finset
namespace RankConjugate

lemma at_zero {g : ℝ} (ug : g ≤ 1) (a l : ℝ) : opt g a l 0=0 := by
  simp [opt,reward,phi,pick,max_eq_right ug]

lemma opt_cont {g : ℝ} (hg : 0 < g) (a l : ℝ) : Continuous (opt g a l) := by
  have C : Continuous (pick g a l) := by
    unfold pick
    exact continuous_const.div (by fun_prop) (fun x => (hg.trans_le (le_max_left _ _)).ne')
  have D := C.log (fun x => (pick_pos hg a l x).ne')
  unfold opt reward phi
  fun_prop

noncomputable def total (n : ℕ) (g a l : ℕ → ℝ) (t : ℝ) :=
  (∑ i ∈ range n, opt (g i) (a i) (l i) t) - dual t

noncomputable def force (n : ℕ) (g a l : ℕ → ℝ) (t : ℝ) :=
  ∑ i ∈ range n, a i * (pick (g i) (a i) (l i) t - 1)

lemma bounded {n : ℕ} {g a l : ℕ → ℝ} (hg : ∀ i<n, 0 < g i ∧ g i ≤ 1)
    (hl : ∀ i<n, 0 < l i)
    (test : ∀ t : ℝ, t < 1 → t ≠ 0 → (force n g a l t - t/(1-t))*t < 0)
    {w : ℝ} (hw : w < 1) :
    total n g a l w ≤ 0 := by
  let I := Set.Icc (min 0 w) (max 0 w)
  have B (x : ℝ) (hx : x ∈ I) : x < 1 := hx.2.trans_lt (max_lt (by norm_num) hw)
  have C : ContinuousOn (total n g a l) I := by
    have T : Continuous (fun x => ∑ i ∈ range n, opt (g i) (a i) (l i) x) :=
      continuous_finsetSum _ (fun i hi => opt_cont (hg i (mem_range.mp hi)).1 _ _)
    have Q : ContinuousOn dual I := by
      unfold dual
      exact (by fun_prop : ContinuousOn (fun x : ℝ => -x) I).sub
        (ContinuousOn.log (by fun_prop) (fun x h => (sub_pos.mpr (B x h)).ne'))
    exact T.continuousOn.sub Q
  have W : w ∈ I := ⟨min_le_right _ _,le_max_right _ _⟩
  obtain ⟨t,ht,htop⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_of_mem W) C
  apply (htop W).trans
  by_cases E : t=0
  · subst t
    have J : (∑ i ∈ range n, opt (g i) (a i) (l i) 0)=0 :=
      sum_eq_zero fun i hi => at_zero (hg i (mem_range.mp hi)).2 _ _
    simp [total,J,dual]
  obtain ⟨s,⟨sl,sr⟩,hs⟩ := shift (B t ht) (test t (B t ht) E)
  have SI : s ∈ I :=
    ⟨(le_min (min_le_left _ _) ht.1).trans sl,sr.trans (max_le (le_max_left _ _) ht.2)⟩
  have A : (∑ i ∈ range n, opt (g i) (a i) (l i) t) -
      (∑ i ∈ range n, opt (g i) (a i) (l i) s) ≤ (t-s)*force n g a l t := by
    unfold force
    rw [← sum_sub_distrib,mul_sum]
    exact sum_le_sum fun i hi => jump (hg i (mem_range.mp hi)).1 (hl i (mem_range.mp hi)) s t
  have T : total n g a l s ≤ total n g a l t := htop SI
  unfold total at T
  linarith only [A,T,hs,dual_support (B s SI) (B t ht)]

lemma recover {y : ℝ} (h : 0 < 1+y) :
    y/(1+y) < 1 ∧ y/(1+y)*y - dual (y/(1+y)) = phi (1+y) := by
  have A : 1-y/(1+y)=1/(1+y) := by field_simp; ring
  constructor
  · rw [div_lt_one h]
    linarith
  · unfold phi dual
    rw [A,Real.log_div one_ne_zero h.ne',Real.log_one]
    field_simp
    ring

end RankConjugate

open RankConjugate Finset

theorem condorcet_rank_log_envelope (n : ℕ) (g a l x : ℕ → ℝ)
    (hg : ∀ i<n, 0 < g i ∧ g i ≤ 1)
    (hl : ∀ i<n, 0 < l i)
    (test : ∀ t : ℝ, t < 1 → t ≠ 0 → (RankConjugate.force n g a l t - t/(1-t))*t < 0)
    (hx : ∀ i<n, 0 < x i ∧ x i ≤ 1/g i)
    (hy : 0 < 1 + ∑ i ∈ range n, a i*(x i-1)) :
    RankConjugate.phi (1 + ∑ i ∈ range n, a i*(x i-1)) ≤ ∑ i ∈ range n, l i * RankConjugate.phi (x i) := by
  let y := ∑ i ∈ range n, a i*(x i-1)
  let t := y/(1+y)
  obtain ⟨D,R⟩ := RankConjugate.recover hy
  have A := RankConjugate.bounded hg hl test D
  have O : t*y - (∑ i ∈ range n, l i*RankConjugate.phi (x i)) ≤
      ∑ i ∈ range n, RankConjugate.opt (g i) (a i) (l i) t := by
    unfold y
    rw [mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    have h := mem_range.mp hi
    exact RankConjugate.optimal (hg i h).1 (hl i h) (hx i h).1 (hx i h).2
  change t*y-RankConjugate.dual t=RankConjugate.phi (1+y) at R
  change (∑ i ∈ range n, RankConjugate.opt (g i) (a i) (l i) t) - RankConjugate.dual t ≤ 0 at A
  change RankConjugate.phi (1+y) ≤ _
  linarith only [A,R,O]
