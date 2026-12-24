import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankCappedAllocation
import AFTD.Kb.GameTheoryEconomics.CondorcetRankCappedPrice

/-!
# condorcet_rank_capped_crossing

Topic: social_choice   Node: 4a324b8d659a

Provenance: helper lemma. OP-4157, IN-2670. For condorcet_rank_shared_reserve in the independent attempt on condorcet_dimension_le_four. See state/campaigns/condorcet_four_tools/bin_caps.md and the opposition problem in https://hexagonmath.org/pdf/2611.00898v1.

Given n nonnegative input masses, x≥.499, nondecreasing caps with cₙ=1, and some j<n with cⱼ>.4 and Gⱼ<.494, either Boolean test admits a cut as in CapRun.Point. Its level is between the adjacent caps and supports P at g plus the residual test mass divided by the weight cap, with the clipped time used on a fractional extension.
-/

open Finset RankSlab
namespace CapRun
noncomputable section
set_option maxHeartbeats 1100000
variable {n k i j : ℕ} {p w c h f : ℕ → ℝ} {u t x q : ℝ}
variable {y g a s : ℝ} {b : Bool}

def Supports (q y : ℝ) := ∀ z, P z - q*z ≤ P y - q*y
lemma roof (y : ℝ) : ∃ q : ℝ, 2/5 ≤ q ∧ q ≤ 1 ∧ Supports q y := by
  have e : P y=y ∨ P y=60/100*y+612/10000 ∨ P y=55/100*y+777/10000 ∨
      P y=50/100*y+963/10000 ∨ P y=45/100*y+1176/10000 ∨ P y=40/100*y+1423/10000 := by
    unfold P
    repeat' first | exact Or.inl rfl | exact rfl | rw [min_def]; split
    all_goals simp
  rcases e with r|r|r|r|r|r
  · refine ⟨1,by norm_num,le_rfl,fun z => ?_⟩
    rw [r]
    linarith only [show P z ≤ z from min_le_left ..]
  · refine ⟨60/100,by norm_num,by norm_num,fun z => ?_⟩
    rw [r]
    linarith only [show P z ≤ 60/100*z+612/10000 by simp [P]]
  · refine ⟨55/100,by norm_num,by norm_num,fun z => ?_⟩
    rw [r]
    linarith only [show P z ≤ 55/100*z+777/10000 by simp [P]]
  · refine ⟨50/100,by norm_num,by norm_num,fun z => ?_⟩
    rw [r]
    linarith only [show P z ≤ 50/100*z+963/10000 by simp [P]]
  · refine ⟨45/100,by norm_num,by norm_num,fun z => ?_⟩
    rw [r]
    linarith only [show P z ≤ 45/100*z+1176/10000 by simp [P]]
  refine ⟨40/100,by norm_num,by norm_num,fun z => ?_⟩
  rw [r]
  linarith only [show P z ≤ 40/100*z+1423/10000 by simp [P]]

lemma endP (e : 247/500 ≤ y) : P y=40/100*y+1423/10000 := by
  unfold P
  rw [show min (45/100*y+1176/10000) (40/100*y+1423/10000) = 40/100*y+1423/10000
    by apply min_eq_right; linarith]
  simp only [min_def]
  split_ifs <;> linarith

lemma contP : Continuous P := by unfold P; fun_prop

lemma fit (h : 2/5 < q) (l : q ≤ 1) : ∃ v, 0 ≤ v ∧ v ≤ 247/500 ∧ Supports q v := by
  obtain ⟨v,⟨vl,vr⟩,e⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 247/500))
    (show Continuous (fun z => P z-q*z) from contP.sub (continuous_const.mul continuous_id)).continuousOn
  refine ⟨v,vl,vr,fun z => ?_⟩
  by_cases zl : z < 0
  · have a : P 0-q*0 ≤ P v-q*v := e (Set.left_mem_Icc.mpr (by norm_num))
    have b : P z ≤ z := min_le_left ..
    rw [show P 0=0 by norm_num [P]] at a
    linarith only [a,b,mul_le_mul_of_nonpos_right l zl.le]
  by_cases zh : 247/500 < z
  · have a : P (247/500)-q*(247/500) ≤ P v-q*v := e (Set.right_mem_Icc.mpr (by norm_num))
    rw [endP le_rfl] at a
    rw [endP zh.le]
    linarith only [a,mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr zh.le)]
  exact e ⟨le_of_not_gt zl,le_of_not_gt zh⟩

lemma antitone {r z : ℝ} (A : Supports q y) (B : Supports r z) (lt : q < r) : z ≤ y := by
  by_contra! e
  linarith only [A z,B y,mul_pos (sub_pos.mpr lt) (sub_pos.mpr e)]

lemma before (h : Supports q y) (ag : a ≤ g) (gy : g ≤ y) :
    P a - q*a ≤ P g - q*g := by
  obtain ⟨t,l,r,e⟩ := RankSlab.split ag gy
  rw [e]
  linarith only [chord (y:=a) (z:=y) l r,mul_le_mul_of_nonneg_left (h a) l]

lemma after (h : Supports q y) (ya : y ≤ a) (ag : a ≤ g) :
    P g - q*g ≤ P a - q*a := by
  obtain ⟨t,l,r,e⟩ := RankSlab.split ya ag
  rw [e]
  linarith only [chord (y:=y) (z:=g) l r,mul_le_mul_of_nonneg_left (h g) (sub_nonneg.mpr r)]

def B (b : Bool) (s : ℝ) := slope b*(s-root b)
def Y (b : Bool) (x s g : ℝ) := g+(x^3-B b s)/cap b x
lemma costs (b : Bool) (xl : 499/1000 ≤ x) : 0 < slope b ∧ slope b ≤ cap b x ∧
    slope b ≤ 1 ∧ init ≤ root b := by
  cases b <;> norm_num [init,cap,RankSlab.slope,root] <;> linarith

lemma ygt (b : Bool) (xl : 499/1000 ≤ x) (sx : s ≤ x) (g : ℝ) : g < Y b x s g := by
  have hs := costs b xl
  have l := mul_le_mul_of_nonneg_left (show s-root b ≤ x-init by linarith [hs.2.2.2]) hs.1.le
  have d := mul_le_mul_of_nonneg_right hs.2.2.1
    (show 0 ≤ x-init by unfold init; linarith)
  have cub : 3*(3/5)^2*x-2*(3/5)^3 ≤ x^3 := RankSlab.cube x (3/5) (by linarith) (by norm_num)
  have e : B b s < x^3 := by unfold B; unfold init at l d; linarith only [l,d,cub,xl]
  exact lt_add_of_pos_right _ (div_pos (sub_pos.mpr e) (hs.1.trans_le hs.2.1))


structure Point (n : ℕ) (p c : ℕ → ℝ) (b : Bool) (x : ℝ) (i : ℕ) (q g s : ℝ) : Prop where
  index : i≤n
  lo : 2/5 ≤ q
  pre : ∀ j < i, c j ≤ q
  post : q ≤ c i
  left : G p i ≤ g
  right : g ≤ 247/500
  exactTime : s=min x (S n p c x i + P g-P (G p i)-q*(g-G p i))
  mid : g=G p i ∨ (i < n ∧ q=c i ∧ g≤G p (i+1))
  support : Supports q (Y b x s g)

lemma between (hp : ∀ i < n, 0 ≤ p i) (xl : 499/1000 ≤ x) (hi : i < n) (hc : 2/5 < c i)
    {v : ℝ} (vh : v≤247/500) (e : Supports (c i) v)
    (l : Y b x (S n p c x i) (G p i) ≤ v)
    (r : v ≤ Y b x (S n p c x (i+1)) (G p (i+1))) (up : Monotone c) :
    ∃ g s, Point n p c b x i (c i) g s := by
  let T := fun g => min x (S n p c x i+P g-P (G p i)-c i*(g-G p i))
  let y := fun g => Y b x (T g) g
  have cont : Continuous y := by
    have hs := costs b xl
    have nz := (hs.1.trans_le hs.2.1).ne'
    unfold y Y B T P
    fun_prop (disch := assumption)
  have low : y (G p i) ≤ v := by
    have ee : T (G p i) = S n p c x i := by
      simp only [T,add_sub_cancel_right,sub_self,mul_zero,sub_zero,min_eq_right upperS]
    unfold y
    rw [ee]; exact l
  have high : v ≤ y (G p (i+1)) := by
    have ee : T (G p (i+1)) ≤ S n p c x (i+1) := by
      rw [diffS hi]
      apply le_trans (min_le_right ..)
      have ee := le_max_right 0 (inc P p i-c i*p i)
      unfold debt inc at *
      linarith only [ee,congrArg (fun a => c i*a) (step p i)]
    have hs := costs b xl
    refine r.trans (add_le_add_right (div_le_div_of_nonneg_right (sub_le_sub_left ?_ _)
      (hs.1.trans_le hs.2.1).le) _)
    exact mul_le_mul_of_nonneg_left (by linarith) hs.1.le
  obtain ⟨g,⟨a,d⟩,eq⟩ := intermediate_value_Icc (ordered hp (Nat.le_succ i) hi)
    cont.continuousOn (show v ∈ Set.Icc _ _ from ⟨low,high⟩)
  have gv : g < v := (ygt b xl (show T g ≤ x from min_le_left ..) g).trans_eq eq
  refine ⟨g,T g,hi.le,hc.le,fun j hj => up hj.le,le_rfl,a,gv.le.trans vh,rfl,
    Or.inr ⟨hi,rfl,d⟩,?_⟩
  change Supports (c i) (y g)
  rw [eq]; exact e

end
end CapRun

open CapRun

theorem condorcet_rank_capped_crossing {n : ℕ} {p c : ℕ → ℝ} {x : ℝ}
    (hp : ∀ i < n, 0 ≤ p i) (xl : 499/1000 ≤ x)
    (up : Monotone c) (free : c n=1) (bad : ∃ j < n, 2/5 < c j ∧ G p j < 247/500) (b : Bool) :
    ∃ i q g s, Point n p c b x i q g s := by
  classical
  let y := fun i => Y b x (S n p c x i) (G p i)
  choose z hz using fun i => roof (y i)
  have ok : ∃ i, z i ≤ c i := ⟨n,(hz n).2.1.trans_eq free.symm⟩
  let i := Nat.find ok
  have hi : i≤n := Nat.find_min' ok ((hz n).2.1.trans_eq free.symm)
  have zi : z i ≤ c i := Nat.find_spec ok
  have early (j : ℕ) (ji : j < i) : c j < z j := lt_of_not_ge (Nat.find_min ok ji)
  have hs := (hz i).2.2
  by_cases e : (∀ j < i, c j ≤ z i) ∧ G p i ≤ 247/500
  · refine ⟨i,z i,G p i,S n p c x i,hi,(hz i).1,e.1,zi,le_rfl,e.2,?_,Or.inl rfl,hs⟩
    simp [min_eq_right upperS]
  obtain ⟨j,ji,strict⟩ : ∃ j, i=j+1 ∧ z i < c j := by
    by_cases small : G p i ≤ 247/500
    · have nn : ¬∀ j < i, c j ≤ z i := fun q => e ⟨q,small⟩
      push Not at nn
      obtain ⟨j,jl,jr⟩ := nn
      exact ⟨i-1,by omega,jr.trans_le (up (by omega))⟩
    obtain ⟨j,jn,cj,gj⟩ := bad
    have jl : j < i := by
      by_contra! a
      exact small ((ordered hp a jn.le).trans gj.le)
    have yl := ygt b xl (show S n p c x i ≤ x from upperS) (G p i)
    have cuty : 247/500 ≤ y i := (lt_of_not_ge small).le.trans yl.le
    have bound : z i ≤ 2/5 := by
      have aa := hs (247/500)
      rw [endP le_rfl,endP cuty] at aa
      by_contra! q
      linarith only [aa,mul_pos (sub_pos.mpr q)
        (sub_pos.mpr (lt_of_le_of_lt (lt_of_not_ge small).le yl) : 0 < y i-247/500)]
    exact ⟨i-1,by omega,bound.trans_lt (cj.trans_le (up (by omega)))⟩
  have lj : j < i := by omega
  have cc := early j lj
  have cl := (hz i).1.trans_lt strict
  obtain ⟨v,_,vh,vs⟩ := fit cl (cc.le.trans (hz j).2.1)
  have l := antitone vs (hz j).2.2 cc
  have r : v ≤ y (j+1) := by rw [← ji]; exact antitone hs vs strict
  obtain ⟨g,s,pf⟩ := between hp xl (lj.trans_le hi) cl vh vs l r up
  exact ⟨j,c j,g,s,pf⟩
