import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsUniformElectoralSpe
import AFTD.Kb.GameTheoryEconomics.SequentialElectoralPlay
import AFTD.Kb.GameTheoryEconomics.UniformElectoralPayoff
import AFTD.Kb.GameTheoryEconomics.UniformElectoralShare
import AFTD.Kb.GameTheoryEconomics.IsValidCandidateAction
import AFTD.Kb.GameTheoryEconomics.UniformElectoralFiveOppositeReply
import AFTD.Kb.GameTheoryEconomics.UniformElectoralFiveOppositeReplyDeterrence
import AFTD.Kb.GameTheoryEconomics.UniformElectoralFiveForcedMedianContinuation
import AFTD.Kb.Tcs.Wt

/-!
# uniform_electoral_five_interior_reply

Topic: equilibria   Node: ad1d3e4a340c

Provenance: helper lemma. Helper for uniform_electoral_five_unique_median, OP-3782. The uniform five-player case of arXiv:2612.23214, Remark 3. The paper leaves the question open. Experiments 66997 and 67042 motivated the case analysis.

In any pure subgame perfect equilibrium of the five-player uniform election, suppose a valid history with at most three moves left has exactly two entries x and y in that order, with 1/4 < x < 1/2 and 3y = 2−x. Then after playing to completion the list of entries is still exactly [x,y].
-/

namespace UEl
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2400000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def shield (xs : List ℝ) (z : ℝ) : Prop :=
  choice z ∧ solo xs z ∧ ∀ t, choice t → ¬win ((xs ++ [z]) ++ [t]) t
def across (x y : ℝ) : Prop := 0 < x ∧ x < m ∧ 3*y = 2-x
lemma across_bound {x y : ℝ} (c : across x y) :
    0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ x < y := by
  unfold across m at c
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

lemma across_safe {x y : ℝ} (c : across x y) : shield [x] y := by
  obtain ⟨hx0,hx1,hy0,hy1,oxy⟩ := across_bound c
  unfold across m at c
  refine ⟨⟨hy0,hy1⟩,?_,?_⟩
  · have p : sh [x,y] x = (x+y)/2 ∧ sh [x,y] y = 1-(y+x)/2 := by
      simp (disch := assumption) only [sh, uniform_electoral_share,List.foldr_cons,List.foldr_nil,
        List.count_cons,List.count_nil,beq_iff_eq,mi1,ma0,mi,ma,lt_self_iff_false,if_true,
        if_false,Nat.cast_add,Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,ltinfo oxy,and_true]
    simp only [solo,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,
      List.cons_append,List.nil_append,p.1,p.2]
    linarith
  · rintro t ⟨ht0,ht1⟩ h
    rcases lt_trichotomy t x with otx | he | oxt
    · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between ht0 hx1 otx, between ht0 hy1 (otx.trans oxy), between hx0 hy1 oxy] at h
      linarith
    · subst t
      simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy] at h
      linarith
    · rcases lt_trichotomy t y with oty | he | oyt
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 ht1 oxt, between hx0 hy1 (oxt.trans oty), between ht0 hy1 oty] at h
        linarith
      · subst t
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy] at h
        linarith
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy, between hx0 ht1 (oxy.trans oyt), between hy0 ht1 oyt] at h
        linarith

lemma pair_shape {x y u v : ℝ} (c : across x y) (big : 4*x > 1)
    (hu : choice u) (hv : choice v) (uv : u ≤ v)
    (h : win [x,y,u,v] u ∧ win [x,y,u,v] v) : u < x ∧ y ≤ v := by
  obtain ⟨hx0,hx1,hy0,hy1,oxy⟩ := across_bound c
  unfold across m at c
  obtain ⟨hu0,hu1⟩ := hu
  obtain ⟨hv0,hv1⟩ := hv
  rcases lt_trichotomy u x with oux | he | oxu
  · rcases lt_trichotomy v u with ovu | he | ouv
    · linarith
    · subst v
      simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hy1 (oux.trans oxy), between hx0 hy1 oxy] at h
      constructor <;> linarith
    · rcases lt_trichotomy v x with ovx | he | oxv
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hv1 ouv, between hu0 hx1 (ouv.trans ovx), between hu0 hy1 ((ouv.trans ovx).trans oxy), between hv0 hx1 ovx, between hv0 hy1 (ovx.trans oxy), between hx0 hy1 oxy] at h
        constructor <;> linarith
      · subst v
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hy1 (oux.trans oxy), between hx0 hy1 oxy] at h
        constructor <;> linarith
      · rcases lt_trichotomy v y with ovy | he | oyv
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hv1 (oux.trans oxv), between hu0 hy1 ((oux.trans oxv).trans ovy), between hx0 hv1 oxv, between hx0 hy1 (oxv.trans ovy), between hv0 hy1 ovy] at h
          constructor <;> linarith
        · subst v
          constructor <;> linarith
        · constructor <;> linarith
  · subst u
    rcases lt_trichotomy v x with ovx | he | oxv
    · linarith
    · subst v
      simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy] at h
      constructor <;> linarith
    · rcases lt_trichotomy v y with ovy | he | oyv
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hv1 oxv, between hx0 hy1 (oxv.trans ovy), between hv0 hy1 ovy] at h
        constructor <;> linarith
      · subst v
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy] at h
        constructor <;> linarith
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy, between hx0 hv1 (oxy.trans oyv), between hy0 hv1 oyv] at h
        constructor <;> linarith
  · rcases lt_trichotomy u y with ouy | he | oyu
    · rcases lt_trichotomy v u with ovu | he | ouv
      · linarith
      · subst v
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hu1 oxu, between hx0 hy1 (oxu.trans ouy), between hu0 hy1 ouy] at h
        constructor <;> linarith
      · rcases lt_trichotomy v y with ovy | he | oyv
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hu1 oxu, between hx0 hv1 (oxu.trans ouv), between hx0 hy1 ((oxu.trans ouv).trans ovy), between hu0 hv1 ouv, between hu0 hy1 (ouv.trans ovy), between hv0 hy1 ovy] at h
          constructor <;> linarith
        · subst v
          simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hu1 oxu, between hx0 hy1 (oxu.trans ouy), between hu0 hy1 ouy] at h
          constructor <;> linarith
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hu1 oxu, between hx0 hy1 (oxu.trans ouy), between hx0 hv1 ((oxu.trans ouy).trans oyv), between hu0 hy1 ouy, between hu0 hv1 (ouy.trans oyv), between hy0 hv1 oyv] at h
          constructor <;> linarith
    · subst u
      rcases lt_trichotomy v y with ovy | he | oyv
      · linarith
      · subst v
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy] at h
        constructor <;> linarith
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy, between hx0 hv1 (oxy.trans oyv), between hy0 hv1 oyv] at h
        constructor <;> linarith
    · rcases lt_trichotomy v u with ovu | he | ouv
      · linarith
      · subst v
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy, between hx0 hu1 (oxy.trans oyu), between hy0 hu1 oyu] at h
        constructor <;> linarith
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy, between hx0 hu1 (oxy.trans oyu), between hx0 hv1 ((oxy.trans oyu).trans ouv), between hy0 hu1 oyu, between hy0 hv1 (oyu.trans ouv), between hu0 hv1 ouv] at h
        constructor <;> linarith

lemma trio_0 {x y u v w : ℝ} (c : across x y) (big : 4*x > 1)
    (oux : u < x) (hu : choice u) (hv : choice v) (hw : choice w) (uv : u ≤ v) (vw : v ≤ w)
    (h : win [x,y,u,v,w] u ∧ win [x,y,u,v,w] v ∧ win [x,y,u,v,w] w) : False := by
  obtain ⟨hx0,hx1,hy0,hy1,oxy⟩ := across_bound c
  unfold across m at c
  obtain ⟨hu0,hu1⟩ := hu
  obtain ⟨hv0,hv1⟩ := hv
  obtain ⟨hw0,hw1⟩ := hw
  rcases lt_trichotomy v u with ovu | he | ouv
  · linarith
  · subst v
    rcases lt_trichotomy w u with owu | he | ouw
    · linarith
    · subst w
      simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hy1 (oux.trans oxy), between hx0 hy1 oxy] at h
      linarith
    · rcases lt_trichotomy w x with owx | he | oxw
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hw1 ouw, between hu0 hx1 (ouw.trans owx), between hu0 hy1 ((ouw.trans owx).trans oxy), between hw0 hx1 owx, between hw0 hy1 (owx.trans oxy), between hx0 hy1 oxy] at h
        linarith
      · subst w
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hy1 (oux.trans oxy), between hx0 hy1 oxy] at h
        linarith
      · rcases lt_trichotomy w y with owy | he | oyw
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hw1 (oux.trans oxw), between hu0 hy1 ((oux.trans oxw).trans owy), between hx0 hw1 oxw, between hx0 hy1 (oxw.trans owy), between hw0 hy1 owy] at h
          linarith
        · subst w
          simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hy1 (oux.trans oxy), between hx0 hy1 oxy] at h
          linarith
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hy1 (oux.trans oxy), between hu0 hw1 ((oux.trans oxy).trans oyw), between hx0 hy1 oxy, between hx0 hw1 (oxy.trans oyw), between hy0 hw1 oyw] at h
          linarith
  · rcases lt_trichotomy v x with ovx | he | oxv
    · rcases lt_trichotomy w v with owv | he | ovw
      · linarith
      · subst w
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hv1 ouv, between hu0 hx1 (ouv.trans ovx), between hu0 hy1 ((ouv.trans ovx).trans oxy), between hv0 hx1 ovx, between hv0 hy1 (ovx.trans oxy), between hx0 hy1 oxy] at h
        linarith
      · rcases lt_trichotomy w x with owx | he | oxw
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hv1 ouv, between hu0 hw1 (ouv.trans ovw), between hu0 hx1 ((ouv.trans ovw).trans owx), between hu0 hy1 (((ouv.trans ovw).trans owx).trans oxy), between hv0 hw1 ovw, between hv0 hx1 (ovw.trans owx), between hv0 hy1 ((ovw.trans owx).trans oxy), between hw0 hx1 owx, between hw0 hy1 (owx.trans oxy), between hx0 hy1 oxy] at h
          linarith
        · subst w
          simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hv1 ouv, between hu0 hx1 (ouv.trans ovx), between hu0 hy1 ((ouv.trans ovx).trans oxy), between hv0 hx1 ovx, between hv0 hy1 (ovx.trans oxy), between hx0 hy1 oxy] at h
          linarith
        · rcases lt_trichotomy w y with owy | he | oyw
          · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
            simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
              List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
              Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hv1 ouv, between hu0 hx1 (ouv.trans ovx), between hu0 hw1 ((ouv.trans ovx).trans oxw), between hu0 hy1 (((ouv.trans ovx).trans oxw).trans owy), between hv0 hx1 ovx, between hv0 hw1 (ovx.trans oxw), between hv0 hy1 ((ovx.trans oxw).trans owy), between hx0 hw1 oxw, between hx0 hy1 (oxw.trans owy), between hw0 hy1 owy] at h
            linarith
          · subst w
            simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
            simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
              List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
              Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hv1 ouv, between hu0 hx1 (ouv.trans ovx), between hu0 hy1 ((ouv.trans ovx).trans oxy), between hv0 hx1 ovx, between hv0 hy1 (ovx.trans oxy), between hx0 hy1 oxy] at h
            linarith
          · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
            simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
              List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
              Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hv1 ouv, between hu0 hx1 (ouv.trans ovx), between hu0 hy1 ((ouv.trans ovx).trans oxy), between hu0 hw1 (((ouv.trans ovx).trans oxy).trans oyw), between hv0 hx1 ovx, between hv0 hy1 (ovx.trans oxy), between hv0 hw1 ((ovx.trans oxy).trans oyw), between hx0 hy1 oxy, between hx0 hw1 (oxy.trans oyw), between hy0 hw1 oyw] at h
            linarith
    · subst v
      rcases lt_trichotomy w x with owx | he | oxw
      · linarith
      · subst w
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hy1 (oux.trans oxy), between hx0 hy1 oxy] at h
        linarith
      · rcases lt_trichotomy w y with owy | he | oyw
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hw1 (oux.trans oxw), between hu0 hy1 ((oux.trans oxw).trans owy), between hx0 hw1 oxw, between hx0 hy1 (oxw.trans owy), between hw0 hy1 owy] at h
          linarith
        · subst w
          simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hy1 (oux.trans oxy), between hx0 hy1 oxy] at h
          linarith
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hy1 (oux.trans oxy), between hu0 hw1 ((oux.trans oxy).trans oyw), between hx0 hy1 oxy, between hx0 hw1 (oxy.trans oyw), between hy0 hw1 oyw] at h
          linarith
    · rcases lt_trichotomy v y with ovy | he | oyv
      · rcases lt_trichotomy w v with owv | he | ovw
        · linarith
        · subst w
          simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hv1 (oux.trans oxv), between hu0 hy1 ((oux.trans oxv).trans ovy), between hx0 hv1 oxv, between hx0 hy1 (oxv.trans ovy), between hv0 hy1 ovy] at h
          linarith
        · rcases lt_trichotomy w y with owy | he | oyw
          · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
            simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
              List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
              Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hv1 (oux.trans oxv), between hu0 hw1 ((oux.trans oxv).trans ovw), between hu0 hy1 (((oux.trans oxv).trans ovw).trans owy), between hx0 hv1 oxv, between hx0 hw1 (oxv.trans ovw), between hx0 hy1 ((oxv.trans ovw).trans owy), between hv0 hw1 ovw, between hv0 hy1 (ovw.trans owy), between hw0 hy1 owy] at h
            linarith
          · subst w
            simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
            simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
              List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
              Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hv1 (oux.trans oxv), between hu0 hy1 ((oux.trans oxv).trans ovy), between hx0 hv1 oxv, between hx0 hy1 (oxv.trans ovy), between hv0 hy1 ovy] at h
            linarith
          · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
            simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
              List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
              Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hv1 (oux.trans oxv), between hu0 hy1 ((oux.trans oxv).trans ovy), between hu0 hw1 (((oux.trans oxv).trans ovy).trans oyw), between hx0 hv1 oxv, between hx0 hy1 (oxv.trans ovy), between hx0 hw1 ((oxv.trans ovy).trans oyw), between hv0 hy1 ovy, between hv0 hw1 (ovy.trans oyw), between hy0 hw1 oyw] at h
            linarith
      · subst v
        rcases lt_trichotomy w y with owy | he | oyw
        · linarith
        · subst w
          simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hy1 (oux.trans oxy), between hx0 hy1 oxy] at h
          linarith
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hy1 (oux.trans oxy), between hu0 hw1 ((oux.trans oxy).trans oyw), between hx0 hy1 oxy, between hx0 hw1 (oxy.trans oyw), between hy0 hw1 oyw] at h
          linarith
      · rcases lt_trichotomy w v with owv | he | ovw
        · linarith
        · subst w
          simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hy1 (oux.trans oxy), between hu0 hv1 ((oux.trans oxy).trans oyv), between hx0 hy1 oxy, between hx0 hv1 (oxy.trans oyv), between hy0 hv1 oyv] at h
          linarith
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hy1 (oux.trans oxy), between hu0 hv1 ((oux.trans oxy).trans oyv), between hu0 hw1 (((oux.trans oxy).trans oyv).trans ovw), between hx0 hy1 oxy, between hx0 hv1 (oxy.trans oyv), between hx0 hw1 ((oxy.trans oyv).trans ovw), between hy0 hv1 oyv, between hy0 hw1 (oyv.trans ovw), between hv0 hw1 ovw] at h
          linarith

lemma trio_1 {x y v w : ℝ} (c : across x y) (big : 4*x > 1)
    (hv : choice v) (hw : choice w) (uv : x ≤ v) (vw : v ≤ w)
    (h : win [x,y,x,v,w] x ∧ win [x,y,x,v,w] v ∧ win [x,y,x,v,w] w) : False := by
  obtain ⟨hx0,hx1,hy0,hy1,oxy⟩ := across_bound c
  unfold across m at c
  obtain ⟨hv0,hv1⟩ := hv
  obtain ⟨hw0,hw1⟩ := hw
  rcases lt_trichotomy v x with ovx | he | oxv
  · linarith
  · subst v
    rcases lt_trichotomy w x with owx | he | oxw
    · linarith
    · subst w
      simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy] at h
      linarith
    · rcases lt_trichotomy w y with owy | he | oyw
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hw1 oxw, between hx0 hy1 (oxw.trans owy), between hw0 hy1 owy] at h
        linarith
      · subst w
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy] at h
        linarith
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy, between hx0 hw1 (oxy.trans oyw), between hy0 hw1 oyw] at h
        linarith
  · rcases lt_trichotomy v y with ovy | he | oyv
    · rcases lt_trichotomy w v with owv | he | ovw
      · linarith
      · subst w
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hv1 oxv, between hx0 hy1 (oxv.trans ovy), between hv0 hy1 ovy] at h
        linarith
      · rcases lt_trichotomy w y with owy | he | oyw
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hv1 oxv, between hx0 hw1 (oxv.trans ovw), between hx0 hy1 ((oxv.trans ovw).trans owy), between hv0 hw1 ovw, between hv0 hy1 (ovw.trans owy), between hw0 hy1 owy] at h
          linarith
        · subst w
          simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hv1 oxv, between hx0 hy1 (oxv.trans ovy), between hv0 hy1 ovy] at h
          linarith
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hv1 oxv, between hx0 hy1 (oxv.trans ovy), between hx0 hw1 ((oxv.trans ovy).trans oyw), between hv0 hy1 ovy, between hv0 hw1 (ovy.trans oyw), between hy0 hw1 oyw] at h
          linarith
    · subst v
      rcases lt_trichotomy w y with owy | he | oyw
      · linarith
      · subst w
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy] at h
        linarith
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy, between hx0 hw1 (oxy.trans oyw), between hy0 hw1 oyw] at h
        linarith
    · rcases lt_trichotomy w v with owv | he | ovw
      · linarith
      · subst w
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy, between hx0 hv1 (oxy.trans oyv), between hy0 hv1 oyv] at h
        linarith
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy, between hx0 hv1 (oxy.trans oyv), between hx0 hw1 ((oxy.trans oyv).trans ovw), between hy0 hv1 oyv, between hy0 hw1 (oyv.trans ovw), between hv0 hw1 ovw] at h
        linarith

lemma trio_2 {x y u v w : ℝ} (c : across x y) (big : 4*x > 1)
    (oxu : x < u) (ouy : u < y) (hu : choice u) (hv : choice v) (hw : choice w) (uv : u ≤ v) (vw : v ≤ w)
    (h : win [x,y,u,v,w] u ∧ win [x,y,u,v,w] v ∧ win [x,y,u,v,w] w) : False := by
  obtain ⟨hx0,hx1,hy0,hy1,oxy⟩ := across_bound c
  unfold across m at c
  obtain ⟨hu0,hu1⟩ := hu
  obtain ⟨hv0,hv1⟩ := hv
  obtain ⟨hw0,hw1⟩ := hw
  rcases lt_trichotomy v u with ovu | he | ouv
  · linarith
  · subst v
    rcases lt_trichotomy w u with owu | he | ouw
    · linarith
    · subst w
      simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hu1 oxu, between hx0 hy1 (oxu.trans ouy), between hu0 hy1 ouy] at h
      linarith
    · rcases lt_trichotomy w y with owy | he | oyw
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hu1 oxu, between hx0 hw1 (oxu.trans ouw), between hx0 hy1 ((oxu.trans ouw).trans owy), between hu0 hw1 ouw, between hu0 hy1 (ouw.trans owy), between hw0 hy1 owy] at h
        linarith
      · subst w
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hu1 oxu, between hx0 hy1 (oxu.trans ouy), between hu0 hy1 ouy] at h
        linarith
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hu1 oxu, between hx0 hy1 (oxu.trans ouy), between hx0 hw1 ((oxu.trans ouy).trans oyw), between hu0 hy1 ouy, between hu0 hw1 (ouy.trans oyw), between hy0 hw1 oyw] at h
        linarith
  · rcases lt_trichotomy v y with ovy | he | oyv
    · rcases lt_trichotomy w v with owv | he | ovw
      · linarith
      · subst w
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hu1 oxu, between hx0 hv1 (oxu.trans ouv), between hx0 hy1 ((oxu.trans ouv).trans ovy), between hu0 hv1 ouv, between hu0 hy1 (ouv.trans ovy), between hv0 hy1 ovy] at h
        linarith
      · rcases lt_trichotomy w y with owy | he | oyw
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hu1 oxu, between hx0 hv1 (oxu.trans ouv), between hx0 hw1 ((oxu.trans ouv).trans ovw), between hx0 hy1 (((oxu.trans ouv).trans ovw).trans owy), between hu0 hv1 ouv, between hu0 hw1 (ouv.trans ovw), between hu0 hy1 ((ouv.trans ovw).trans owy), between hv0 hw1 ovw, between hv0 hy1 (ovw.trans owy), between hw0 hy1 owy] at h
          linarith
        · subst w
          simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hu1 oxu, between hx0 hv1 (oxu.trans ouv), between hx0 hy1 ((oxu.trans ouv).trans ovy), between hu0 hv1 ouv, between hu0 hy1 (ouv.trans ovy), between hv0 hy1 ovy] at h
          linarith
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hu1 oxu, between hx0 hv1 (oxu.trans ouv), between hx0 hy1 ((oxu.trans ouv).trans ovy), between hx0 hw1 (((oxu.trans ouv).trans ovy).trans oyw), between hu0 hv1 ouv, between hu0 hy1 (ouv.trans ovy), between hu0 hw1 ((ouv.trans ovy).trans oyw), between hv0 hy1 ovy, between hv0 hw1 (ovy.trans oyw), between hy0 hw1 oyw] at h
          linarith
    · subst v
      rcases lt_trichotomy w y with owy | he | oyw
      · linarith
      · subst w
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hu1 oxu, between hx0 hy1 (oxu.trans ouy), between hu0 hy1 ouy] at h
        linarith
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hu1 oxu, between hx0 hy1 (oxu.trans ouy), between hx0 hw1 ((oxu.trans ouy).trans oyw), between hu0 hy1 ouy, between hu0 hw1 (ouy.trans oyw), between hy0 hw1 oyw] at h
        linarith
    · rcases lt_trichotomy w v with owv | he | ovw
      · linarith
      · subst w
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hu1 oxu, between hx0 hy1 (oxu.trans ouy), between hx0 hv1 ((oxu.trans ouy).trans oyv), between hu0 hy1 ouy, between hu0 hv1 (ouy.trans oyv), between hy0 hv1 oyv] at h
        linarith
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hu1 oxu, between hx0 hy1 (oxu.trans ouy), between hx0 hv1 ((oxu.trans ouy).trans oyv), between hx0 hw1 (((oxu.trans ouy).trans oyv).trans ovw), between hu0 hy1 ouy, between hu0 hv1 (ouy.trans oyv), between hu0 hw1 ((ouy.trans oyv).trans ovw), between hy0 hv1 oyv, between hy0 hw1 (oyv.trans ovw), between hv0 hw1 ovw] at h
        linarith

lemma trio_3 {x y v w : ℝ} (c : across x y) (big : 4*x > 1)
    (hv : choice v) (hw : choice w) (uv : y ≤ v) (vw : v ≤ w)
    (h : win [x,y,y,v,w] y ∧ win [x,y,y,v,w] v ∧ win [x,y,y,v,w] w) : False := by
  obtain ⟨hx0,hx1,hy0,hy1,oxy⟩ := across_bound c
  unfold across m at c
  obtain ⟨hv0,hv1⟩ := hv
  obtain ⟨hw0,hw1⟩ := hw
  rcases lt_trichotomy v y with ovy | he | oyv
  · linarith
  · subst v
    rcases lt_trichotomy w y with owy | he | oyw
    · linarith
    · subst w
      simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy] at h
      linarith
    · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy, between hx0 hw1 (oxy.trans oyw), between hy0 hw1 oyw] at h
      linarith
  · rcases lt_trichotomy w v with owv | he | ovw
    · linarith
    · subst w
      simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy, between hx0 hv1 (oxy.trans oyv), between hy0 hv1 oyv] at h
      linarith
    · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy, between hx0 hv1 (oxy.trans oyv), between hx0 hw1 ((oxy.trans oyv).trans ovw), between hy0 hv1 oyv, between hy0 hw1 (oyv.trans ovw), between hv0 hw1 ovw] at h
      linarith

lemma trio_4 {x y u v w : ℝ} (c : across x y) (big : 4*x > 1)
    (oyu : y < u) (hu : choice u) (hv : choice v) (hw : choice w) (uv : u ≤ v) (vw : v ≤ w)
    (h : win [x,y,u,v,w] u ∧ win [x,y,u,v,w] v ∧ win [x,y,u,v,w] w) : False := by
  obtain ⟨hx0,hx1,hy0,hy1,oxy⟩ := across_bound c
  unfold across m at c
  obtain ⟨hu0,hu1⟩ := hu
  obtain ⟨hv0,hv1⟩ := hv
  obtain ⟨hw0,hw1⟩ := hw
  rcases lt_trichotomy v u with ovu | he | ouv
  · linarith
  · subst v
    rcases lt_trichotomy w u with owu | he | ouw
    · linarith
    · subst w
      simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy, between hx0 hu1 (oxy.trans oyu), between hy0 hu1 oyu] at h
      linarith
    · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy, between hx0 hu1 (oxy.trans oyu), between hx0 hw1 ((oxy.trans oyu).trans ouw), between hy0 hu1 oyu, between hy0 hw1 (oyu.trans ouw), between hu0 hw1 ouw] at h
      linarith
  · rcases lt_trichotomy w v with owv | he | ovw
    · linarith
    · subst w
      simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy, between hx0 hu1 (oxy.trans oyu), between hx0 hv1 ((oxy.trans oyu).trans ouv), between hy0 hu1 oyu, between hy0 hv1 (oyu.trans ouv), between hu0 hv1 ouv] at h
      linarith
    · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy, between hx0 hu1 (oxy.trans oyu), between hx0 hv1 ((oxy.trans oyu).trans ouv), between hx0 hw1 (((oxy.trans oyu).trans ouv).trans ovw), between hy0 hu1 oyu, between hy0 hv1 (oyu.trans ouv), between hy0 hw1 ((oyu.trans ouv).trans ovw), between hu0 hv1 ouv, between hu0 hw1 (ouv.trans ovw), between hv0 hw1 ovw] at h
      linarith

lemma trio_shape {x y u v w : ℝ} (c : across x y) (big : 4*x > 1)
    (hu : choice u) (hv : choice v) (hw : choice w) (uv : u ≤ v) (vw : v ≤ w)
    (h : win [x,y,u,v,w] u ∧ win [x,y,u,v,w] v ∧ win [x,y,u,v,w] w) : False := by
  rcases lt_trichotomy u x with oux | he | oxu
  · exact trio_0 c big oux hu hv hw uv vw h
  · subst u
    exact trio_1 c big hv hw uv vw h
  · rcases lt_trichotomy u y with ouy | he | oyu
    · exact trio_2 c big oxu ouy hu hv hw uv vw h
    · subst u
      exact trio_3 c big hv hw uv vw h
    · exact trio_4 c big oyu hu hv hw uv vw h

lemma win_perm {xs ys : List ℝ} (p : xs.Perm ys) {a : ℝ} (w : win xs a) :
    win ys a := by
  intro t ht
  rw [← perm p]
  exact w _ (p.mem_iff.mpr ht)

lemma sealed {a x y b : ℝ} (ha0 : 0 ≤ a) (oax : a < x) (oxm : x < m) (omy : m < y)
    (oyb : y < b) (hb1 : b ≤ 1) (gap : y-x < 1/2)
    (l : 1/4 ≤ (a+x)/2) (r : 1/4 ≤ 1-(y+b)/2)
    (al : a ≤ 1-(y+b)/2) (br : 1-b ≤ (a+x)/2)
    (t : ℝ) (ht : choice t) : ¬win [a,x,y,b,t] t := by
  intro h
  obtain ⟨ht0,ht1⟩ := ht
  have oxy := oxm.trans omy
  have hx0 := ha0.trans oax.le
  have hy0 := hx0.trans oxy.le
  have hb0 := hy0.trans oyb.le
  have hy1 := oyb.le.trans hb1
  have hx1 := oxy.le.trans hy1
  have ha1 := oax.le.trans hx1
  unfold m at oxm omy
  rcases lt_trichotomy t a with ota | he | oat
  · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
    simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
      List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between ht0 ha1 ota, between ht0 hx1 (ota.trans oax), between ht0 hy1 ((ota.trans oax).trans oxy), between ht0 hb1 (((ota.trans oax).trans oxy).trans oyb), between ha0 hx1 oax, between ha0 hy1 (oax.trans oxy), between ha0 hb1 ((oax.trans oxy).trans oyb), between hx0 hy1 oxy, between hx0 hb1 (oxy.trans oyb), between hy0 hb1 oyb] at h
    linarith
  · subst t
    simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
    simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
      List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between ha0 hx1 oax, between ha0 hy1 (oax.trans oxy), between ha0 hb1 ((oax.trans oxy).trans oyb), between hx0 hy1 oxy, between hx0 hb1 (oxy.trans oyb), between hy0 hb1 oyb] at h
    linarith
  · rcases lt_trichotomy t x with otx | he | oxt
    · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between ha0 ht1 oat, between ha0 hx1 (oat.trans otx), between ha0 hy1 ((oat.trans otx).trans oxy), between ha0 hb1 (((oat.trans otx).trans oxy).trans oyb), between ht0 hx1 otx, between ht0 hy1 (otx.trans oxy), between ht0 hb1 ((otx.trans oxy).trans oyb), between hx0 hy1 oxy, between hx0 hb1 (oxy.trans oyb), between hy0 hb1 oyb] at h
      linarith
    · subst t
      simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between ha0 hx1 oax, between ha0 hy1 (oax.trans oxy), between ha0 hb1 ((oax.trans oxy).trans oyb), between hx0 hy1 oxy, between hx0 hb1 (oxy.trans oyb), between hy0 hb1 oyb] at h
      linarith
    · rcases lt_trichotomy t y with oty | he | oyt
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between ha0 hx1 oax, between ha0 ht1 (oax.trans oxt), between ha0 hy1 ((oax.trans oxt).trans oty), between ha0 hb1 (((oax.trans oxt).trans oty).trans oyb), between hx0 ht1 oxt, between hx0 hy1 (oxt.trans oty), between hx0 hb1 ((oxt.trans oty).trans oyb), between ht0 hy1 oty, between ht0 hb1 (oty.trans oyb), between hy0 hb1 oyb] at h
        linarith
      · subst t
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between ha0 hx1 oax, between ha0 hy1 (oax.trans oxy), between ha0 hb1 ((oax.trans oxy).trans oyb), between hx0 hy1 oxy, between hx0 hb1 (oxy.trans oyb), between hy0 hb1 oyb] at h
        linarith
      · rcases lt_trichotomy t b with otb | he | obt
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between ha0 hx1 oax, between ha0 hy1 (oax.trans oxy), between ha0 ht1 ((oax.trans oxy).trans oyt), between ha0 hb1 (((oax.trans oxy).trans oyt).trans otb), between hx0 hy1 oxy, between hx0 ht1 (oxy.trans oyt), between hx0 hb1 ((oxy.trans oyt).trans otb), between hy0 ht1 oyt, between hy0 hb1 (oyt.trans otb), between ht0 hb1 otb] at h
          linarith
        · subst t
          simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between ha0 hx1 oax, between ha0 hy1 (oax.trans oxy), between ha0 hb1 ((oax.trans oxy).trans oyb), between hx0 hy1 oxy, between hx0 hb1 (oxy.trans oyb), between hy0 hb1 oyb] at h
          linarith
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between ha0 hx1 oax, between ha0 hy1 (oax.trans oxy), between ha0 hb1 ((oax.trans oxy).trans oyb), between ha0 ht1 (((oax.trans oxy).trans oyb).trans obt), between hx0 hy1 oxy, between hx0 hb1 (oxy.trans oyb), between hx0 ht1 ((oxy.trans oyb).trans obt), between hy0 hb1 oyb, between hy0 ht1 (oyb.trans obt), between hb0 ht1 obt] at h
          linarith


lemma outer {x y u v : ℝ} (c : across x y) (big : 4*x > 1)
    (hu : choice u) (hv : choice v) (oux : u < x) (ylo : y ≤ v)
    (h : win [x,y,u,v] u ∧ win [x,y,u,v] v) :
    ∃ z w, shield [x,y,u] w ∧ choice z ∧ solo [x,y,v] z ∧
      (shield [x,y,v] z ∨ solo [x,y,u,v] w) := by
  obtain ⟨hx0,hx1,hy0,hy1,oxy⟩ := across_bound c
  obtain ⟨hu0,hu1⟩ := hu
  obtain ⟨hv0,hv1⟩ := hv
  unfold across m at c
  let z := (u+x)/2
  let w := 1-z
  have hz0 : 0 ≤ z := by unfold z; linarith
  have hz1 : z ≤ 1 := by unfold z; linarith
  have hw0 : 0 ≤ w := by unfold w; linarith
  have hw1 : w ≤ 1 := by unfold w; linarith
  have ozx : z < x := by unfold z; linarith
  have oyw : y < w := by unfold w z; linarith
  have ez : z = (u+x)/2 := rfl
  have ew : w = 1-z := rfl
  have permR : ∀ t : ℝ, ([x,y,u,w] ++ [t]).Perm [u,x,y,w,t] :=
    fun _ => List.perm_middle (l₁ := [x,y]) (l₂ := [w,_])
  rcases ylo.eq_or_lt with he|oyv
  · subst v
    simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
    simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
      List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hy1 (oux.trans oxy), between hx0 hy1 oxy] at h
    have hw : shield [x,y,u] w := by
      refine ⟨⟨hw0,hw1⟩,?_,?_⟩
      · simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hy1 (oux.trans oxy), between hu0 hw1 ((oux.trans oxy).trans oyw), between hx0 hy1 oxy, between hx0 hw1 (oxy.trans oyw), between hy0 hw1 oyw]
        repeat' apply And.intro
        all_goals linarith
      · intro t ht wt
        apply (sealed hu0 oux (by unfold m;linarith) (by unfold m;linarith) oyw hw1
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          t ht) (win_perm (permR t) wt)
    have sl : solo [x,y,y] z := by
      simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hz0 hx1 ozx, between hz0 hy1 (ozx.trans oxy), between hx0 hy1 oxy]
      repeat' apply And.intro
      all_goals linarith
    refine ⟨z,w,hw,⟨hz0,hz1⟩,sl,?_⟩
    right
    simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
    simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
      List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hy1 (oux.trans oxy), between hu0 hw1 ((oux.trans oxy).trans oyw), between hx0 hy1 oxy, between hx0 hw1 (oxy.trans oyw), between hy0 hw1 oyw]
    repeat' apply And.intro
    all_goals linarith
  · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
    simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
      List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hy1 (oux.trans oxy), between hu0 hv1 ((oux.trans oxy).trans oyv), between hx0 hy1 oxy, between hx0 hv1 (oxy.trans oyv), between hy0 hv1 oyv] at h
    have hw : shield [x,y,u] w := by
      refine ⟨⟨hw0,hw1⟩,?_,?_⟩
      · simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hy1 (oux.trans oxy), between hu0 hw1 ((oux.trans oxy).trans oyw), between hx0 hy1 oxy, between hx0 hw1 (oxy.trans oyw), between hy0 hw1 oyw]
        repeat' apply And.intro
        all_goals linarith
      · intro t ht wt
        apply (sealed hu0 oux (by unfold m;linarith) (by unfold m;linarith) oyw hw1
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          t ht) (win_perm (permR t) wt)
    have sl : solo [x,y,v] z := by
      simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hz0 hx1 ozx, between hz0 hy1 (ozx.trans oxy), between hz0 hv1 ((ozx.trans oxy).trans oyv), between hx0 hy1 oxy, between hx0 hv1 (oxy.trans oyv), between hy0 hv1 oyv]
      repeat' apply And.intro
      all_goals linarith
    refine ⟨z,w,hw,⟨hz0,hz1⟩,sl,?_⟩
    left
    refine ⟨⟨hz0,hz1⟩,sl,?_⟩
    intro t ht wt
    have p : ([x,y,v,z] ++ [t]).Perm [z,x,y,v,t] :=
      List.perm_middle (l₁ := [x,y,v]) (l₂ := [t])
    exact (sealed hz0 ozx (by unfold m;linarith) (by unfold m;linarith) oyv hv1
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      t ht) (win_perm p wt)

lemma findlast {σ : List (Option ℝ) → Option ℝ} (hs : is_uniform_electoral_spe 5 σ)
    (h : List (Option ℝ)) (k : ℕ) (vh : valid h) (len : h.length+k=5)
    (ps : List ℝ) (v : ℝ)
    (endp : positions (sequential_electoral_play σ k h) = positions h ++ (ps ++ [v])) :
    ∃ (q : List (Option ℝ)) (t : ℕ), valid q ∧ q.length+(t+1)=5 ∧ t+ps.length+1 ≤ k ∧
      positions q = positions h ++ ps ∧ σ q = some v ∧
      positions (sequential_electoral_play σ (t+1) q) = positions q ++ [v] := by
  induction k generalizing h ps with
  | zero =>
    change positions h = positions h ++ (ps ++ [v]) at endp
    have e := congrArg List.length endp
    simp at e
  | succ k ih =>
    have va := (hs h (by omega) vh).1
    change positions (sequential_electoral_play σ k (h ++ [σ h])) =
      positions h ++ (ps ++ [v]) at endp
    cases a : σ h with
    | none =>
      rw [a] at va endp
      have loc : positions (h ++ [none]) = positions h := by rw [pos_add];simp
      obtain ⟨q,t,vq,lq,bq,pq,aq,eq⟩ :=
        ih _ (playable vh va) (by simp;omega) ps (by rw [loc];exact endp)
      rw [loc] at pq
      exact ⟨q,t,vq,lq,by omega,pq,aq,eq⟩
    | some u =>
      rw [a] at va endp
      have loc : positions (h ++ [some u]) = positions h ++ [u] := pos_add _ _
      obtain ⟨ys,e,_⟩ := play_rest hs k (h ++ [some u]) (playable vh va) (by simp;omega)
      have eq : u :: ys = ps ++ [v] := by
        rw [e,loc,List.append_assoc] at endp
        exact List.append_cancel_left endp
      cases ps with
      | nil =>
        have en : u = v := (List.cons.inj eq).1
        subst u
        refine ⟨h,k,vh,len,by simp,by simp,a,?_⟩
        change positions (sequential_electoral_play σ k (h ++ [σ h])) = _
        rw [a]
        exact endp
      | cons x xs =>
        have en : u = x := (List.cons.inj eq).1
        subst x
        obtain ⟨q,t,vq,lq,bq,pq,aq,eq'⟩ :=
          ih _ (playable vh va) (by simp;omega) xs (by rw [loc,List.append_assoc];exact endp)
        rw [loc,List.append_assoc] at pq
        exact ⟨q,t,vq,lq,by simp;omega,pq,aq,eq'⟩

lemma best_against {σ : List (Option ℝ) → Option ℝ} (hs : is_uniform_electoral_spe 5 σ)
    {q : List (Option ℝ)} {t : ℕ} (vq : valid q) (lq : q.length+(t+1)=5)
    {v : ℝ} (aq : σ q = some v)
    (eq : positions (sequential_electoral_play σ (t+1) q) = positions q ++ [v])
    (z : ℝ) (hz : choice z) :
    value (positions (sequential_electoral_play σ t (q ++ [some z]))) z ≤
      value (positions q ++ [v]) v := by
  have opt := (hs q (by omega) vq).2 (some z) hz
  rw [show 5-(q.length+1)=t by omega,payoff_eq,payoff_eq] at opt
  change score _ _ ≤ score (positions (sequential_electoral_play σ (t+1) q)) (σ q) at opt
  rw [eq,aq] at opt
  exact opt

lemma rest_after {σ : List (Option ℝ) → Option ℝ} (hs : is_uniform_electoral_spe 5 σ)
    {q : List (Option ℝ)} {t : ℕ} (vq : valid q) (lq : q.length+(t+1)=5)
    {v : ℝ} (av : choice v) :
    ∃ ys, positions (sequential_electoral_play σ t (q ++ [some v])) = (positions q ++ [v]) ++ ys ∧
      Rest (positions q ++ [v]) t ys := by
  obtain ⟨ys,e,r⟩ := play_rest hs t (q ++ [some v]) (playable vq av) (by simp;omega)
  rw [pos_add] at e r
  exact ⟨ys,e,r⟩

lemma secure {σ : List (Option ℝ) → Option ℝ} (hs : is_uniform_electoral_spe 5 σ)
    {q : List (Option ℝ)} {t : ℕ} (vq : valid q) (lq : q.length+(t+1)=5)
    {v : ℝ} (aq : σ q = some v)
    (eq : positions (sequential_electoral_play σ (t+1) q) = positions q ++ [v])
    {z : ℝ} (hz : choice z) (sl : solo (positions q) z)
    (block : ∀ ys, Rest (positions q ++ [z]) t ys → ys = []) :
    1 ≤ value (positions q ++ [v]) v := by
  obtain ⟨ys,p,r⟩ := rest_after hs vq lq hz
  have e := best_against hs vq lq aq eq z hz
  rw [p,block ys r,List.append_nil,val_solo sl] at e
  exact e

lemma shielded {xs ys : List ℝ} {t : ℕ} {z : ℝ}
    (a : shield xs z) (k : t ≤ 1) (r : Rest (xs ++ [z]) t ys) : ys = [] := by
  have sz := r.size
  match ys with
  | [] => rfl
  | [u] => exact (a.2.2 u (r.bounds u (by simp)) (r.wins u (by simp))).elim
  | _ :: _ :: _ => simp at sz;omega

def Escape (xs : List ℝ) (u v : ℝ) : Prop :=
  ∃ z, choice z ∧ solo (xs ++ [u]) z ∧
    (shield (xs ++ [u]) z ∨ ∃ w, choice w ∧ solo (xs ++ [u,v]) w)

lemma escape_pair {x y u v : ℝ} (c : across x y) (big : 4*x > 1)
    (hu : choice u) (hv : choice v)
    (h : win [x,y,u,v] u ∧ win [x,y,u,v] v) : Escape [x,y] u v := by
  rcases le_total u v with uv|vu
  · obtain ⟨a,b⟩ := pair_shape c big hu hv uv h
    obtain ⟨_,w,k,_⟩ := outer c big hu hv a b h
    exact ⟨w,k.1,k.2.1,.inl k⟩
  · have p : [x,y,u,v].Perm [x,y,v,u] := (List.Perm.swap v u []).append_left [x,y]
    have g := And.intro (win_perm p h.2) (win_perm p h.1)
    obtain ⟨a,b⟩ := pair_shape c big hv hu vu g
    obtain ⟨z,w,k,zv,zs,alt⟩ := outer c big hv hu a b g
    refine ⟨z,zv,zs,?_⟩
    rcases alt with e|e
    · exact .inl e
    · right
      refine ⟨w,k.1,?_⟩
      intro t ht
      have et := e t (p.mem_iff.mp ht)
      rw [← perm (p.append_right [w])] at et
      exact et

lemma no_escape {σ : List (Option ℝ) → Option ℝ} (hs : is_uniform_electoral_spe 5 σ)
    {h : List (Option ℝ)} {k : ℕ} (vh : valid h) (len : h.length+k=5) (k3 : k ≤ 3)
    {u v : ℝ} (o : positions (sequential_electoral_play σ k h) = positions h ++ [u,v])
    (g : win (positions h ++ [u,v]) u ∧ win (positions h ++ [u,v]) v)
    (esc : Escape (positions h) u v) : False := by
  obtain ⟨q,t,vq,lq,tb,pq,aq,eq⟩ := findlast hs h k vh len [u] v o
  have r : t ≤ 1 := by simp at tb;omega
  have loss : value (positions q ++ [v]) v < 1 := by
    rw [pq,List.append_assoc]
    exact val_pair g.1 g.2
  obtain ⟨z,vz,sz,alt⟩ := esc
  rw [← pq] at sz
  by_cases ht : t = 0
  · apply (not_le.mpr loss) (secure hs vq lq aq eq vz sz ?_)
    intro ys d
    exact List.eq_nil_of_length_eq_zero (by have := d.size;omega)
  rcases alt with shz|⟨w,vw,sw⟩
  · rw [← pq] at shz
    exact (not_le.mpr loss) (secure hs vq lq aq eq vz sz (fun _ => shielded shz r))
  · have vv := (hs q (by omega) vq).1
    rw [aq] at vv
    obtain ⟨ys,p,d⟩ := rest_after hs vq lq (v:=v) vv
    change positions (sequential_electoral_play σ t (q ++ [σ q])) = _ at eq
    rw [aq,p] at eq
    have ey : ys = [] := List.append_cancel_left (show (positions q ++ [v]) ++ ys =
      (positions q ++ [v]) ++ [] by rw [List.append_nil,eq])
    subst ys
    rcases d.last (by omega) with ⟨_,last⟩|⟨ps,b,e,_⟩
    · have a := last w vw
      rw [List.append_nil,pq,List.append_assoc (positions h) [u]] at a
      have b : value ((positions h ++ [u,v]) ++ [w]) w = 1 := val_solo sw
      exact (not_le.mpr (show (0:ℝ) < 1 by norm_num)) (b.ge.trans a)
    · simp at e

lemma sort3 (u v w : ℝ) :
    ∃ a b c : ℝ, a ≤ b ∧ b ≤ c ∧ [u,v,w].Perm [a,b,c] := by
  have insert (x y z : ℝ) (xy : x ≤ y) :
      ∃ a b c : ℝ, a ≤ b ∧ b ≤ c ∧ [x,y,z].Perm [a,b,c] := by
    rcases le_total y z with h|h
    · exact ⟨x,y,z,xy,h,List.Perm.refl _⟩
    rcases le_total x z with e|e
    · exact ⟨x,z,y,e,h,List.Perm.cons x (List.Perm.swap z y [])⟩
    exact ⟨z,x,y,e,xy,List.perm_middle (l₁:=[x,y]) (l₂:=[])⟩
  rcases le_total u v with h|h
  · exact insert u v w h
  obtain ⟨a,b,c,e,f,p⟩ := insert v u w h
  exact ⟨a,b,c,e,f,(List.Perm.swap v u [w]).trans p⟩

lemma big_rest {σ : List (Option ℝ) → Option ℝ} (hs : is_uniform_electoral_spe 5 σ)
    {h : List (Option ℝ)} {k : ℕ} (vh : valid h) (len : h.length+k=5) (k3 : k ≤ 3)
    {x y : ℝ} (loc : positions h = [x,y]) (c : across x y) (big : 4*x > 1) :
    positions (sequential_electoral_play σ k h) = [x,y] := by
  obtain ⟨ys,o,d⟩ := play_rest hs k h vh len
  rw [loc] at o d
  have sz := d.size
  match ys with
  | [] => exact o
  | [u] => exact ((across_safe c).2.2 u (d.bounds u (by simp)) (d.wins u (by simp))).elim
  | [u,v] =>
    have g : win [x,y,u,v] u ∧ win [x,y,u,v] v :=
      ⟨d.wins u (by simp),d.wins v (by simp)⟩
    have esc := escape_pair c big (d.bounds u (by simp)) (d.bounds v (by simp)) g
    exfalso
    apply no_escape hs vh len k3 (u:=u) (v:=v)
    · rw [loc];exact o
    · rw [loc];exact g
    · rw [loc];exact esc
  | [u,v,w] =>
    obtain ⟨a,b,z,ab,bz,p⟩ := sort3 u v w
    have bounds (t : ℝ) (ht : t ∈ [a,b,z]) := d.bounds _ (p.mem_iff.mpr ht)
    have wins (t : ℝ) (ht : t ∈ [a,b,z]) :=
      win_perm (p.append_left [x,y]) (d.wins _ (p.mem_iff.mpr ht))
    exact (trio_shape c big (bounds a (by simp)) (bounds b (by simp)) (bounds z (by simp))
      ab bz ⟨wins a (by simp),wins b (by simp),wins z (by simp)⟩).elim
  | _ :: _ :: _ :: _ :: _ => simp at sz;omega

end
end UEl

theorem uniform_electoral_five_interior_reply {σ : List (Option ℝ) → Option ℝ}
    (hs : is_uniform_electoral_spe 5 σ) {h : List (Option ℝ)} {k : ℕ}
    (vh : ∀ a ∈ h, is_valid_candidate_action a) (len : h.length + k = 5)
    (k3 : k ≤ 3) {x y : ℝ} (loc : h.filterMap id = [x,y])
    (hx : 1/4 < x) (xm : x < 1/2) (hy : 3*y = 2-x) :
    (sequential_electoral_play σ k h).filterMap id = [x,y] := by
  exact UEl.big_rest hs vh len k3 loc ⟨by linarith,xm,hy⟩ (by linarith)
