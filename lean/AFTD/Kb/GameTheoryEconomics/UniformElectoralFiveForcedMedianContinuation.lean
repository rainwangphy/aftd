import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsUniformElectoralSpe
import AFTD.Kb.GameTheoryEconomics.IsValidCandidateAction
import AFTD.Kb.GameTheoryEconomics.UniformElectoralPayoff
import AFTD.Kb.GameTheoryEconomics.UniformElectoralShare
import AFTD.Kb.GameTheoryEconomics.SequentialElectoralPlay
import AFTD.Kb.GameTheoryEconomics.UniformElectoralFiveOppositeReply
import AFTD.Kb.GameTheoryEconomics.UniformElectoralFiveOppositeReplyDeterrence
import AFTD.Kb.GameTheoryEconomics.UniformElectoralFiveLastResponse
import AFTD.Kb.GameTheoryEconomics.UniformElectoralSpeNonnegative
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Wt

/-!
# uniform_electoral_five_forced_median_continuation

Topic: equilibria   Node: f5823b2f9bee

Provenance: helper lemma. OP-3782. Uniform version of the election in arXiv:2612.23214, Section 2 and Section 4.5, Remark 3. Its nonuniform five-player example excludes this outcome. It leaves the uniform question open. This is part of an existence proof for the median outcome. Exact checks of candidate replies in experiments 66994 and 66995 motivated the proof.

In every pure subgame perfect equilibrium of the five-player uniform election, continuation play after a first entry at 1/2 consists of three abstentions followed by a final entry at 1/2. This applies whether or not the profile chooses that opening.
-/

namespace UEl
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2400000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
lemma middle {x u : ℝ} (hx : choice x) (ne : x ≠ m) (hu : choice u)
    (h : win [m,x,u] x) : 6*x ≥ 1 ∧ 6*(1-x) ≥ 1 := by
  obtain ⟨hx0,hx1⟩ := hx
  obtain ⟨hu0,hu1⟩ := hu
  have hm0 := ml
  have hm1 := mr
  rcases lt_or_gt_of_ne ne with oxm | omx
  · rcases lt_trichotomy u x with oux | he | oxu
    · simp only [win, List.forall_mem_cons,List.forall_mem_nil,and_true,true_and,List.nil_append,List.cons_append] at h
      simp (disch := assumption) only [sh,uniform_electoral_share,List.foldr_cons,
        List.foldr_nil,List.count_cons,List.count_nil,beq_iff_eq,mi1,ma0,mi,ma,
        lt_self_iff_false, if_true, if_false,Nat.cast_add,Nat.cast_zero,Nat.cast_one,
        add_zero, zero_add,div_one, sub_zero, and_true, true_and, le_refl, ltinfo oux, ltinfo (oux.trans oxm), ltinfo oxm] at h
      unfold m at *
      constructor <;> linarith
    · subst u
      simp only [win, List.forall_mem_cons,List.forall_mem_nil,and_true,true_and,List.nil_append,List.cons_append] at h
      simp (disch := assumption) only [sh,uniform_electoral_share,List.foldr_cons,
        List.foldr_nil,List.count_cons,List.count_nil,beq_iff_eq,mi1,ma0,mi,ma,
        lt_self_iff_false, if_true, if_false,Nat.cast_add,Nat.cast_zero,Nat.cast_one,
        add_zero, zero_add,div_one, sub_zero, and_true, true_and, le_refl, ltinfo oxm] at h
      unfold m at *
      constructor <;> linarith
    · rcases lt_trichotomy u m with oum | he | omu
      · simp only [win, List.forall_mem_cons,List.forall_mem_nil,and_true,true_and,List.nil_append,List.cons_append] at h
        simp (disch := assumption) only [sh,uniform_electoral_share,List.foldr_cons,
          List.foldr_nil,List.count_cons,List.count_nil,beq_iff_eq,mi1,ma0,mi,ma,
          lt_self_iff_false, if_true, if_false,Nat.cast_add,Nat.cast_zero,Nat.cast_one,
          add_zero, zero_add,div_one, sub_zero, and_true, true_and, le_refl, ltinfo oxu, ltinfo (oxu.trans oum), ltinfo oum] at h
        unfold m at *
        constructor <;> linarith
      · subst u
        simp only [win, List.forall_mem_cons,List.forall_mem_nil,and_true,true_and,List.nil_append,List.cons_append] at h
        simp (disch := assumption) only [sh,uniform_electoral_share,List.foldr_cons,
          List.foldr_nil,List.count_cons,List.count_nil,beq_iff_eq,mi1,ma0,mi,ma,
          lt_self_iff_false, if_true, if_false,Nat.cast_add,Nat.cast_zero,Nat.cast_one,
          add_zero, zero_add,div_one, sub_zero, and_true, true_and, le_refl, ltinfo oxm] at h
        unfold m at *
        constructor <;> linarith
      · simp only [win, List.forall_mem_cons,List.forall_mem_nil,and_true,true_and,List.nil_append,List.cons_append] at h
        simp (disch := assumption) only [sh,uniform_electoral_share,List.foldr_cons,
          List.foldr_nil,List.count_cons,List.count_nil,beq_iff_eq,mi1,ma0,mi,ma,
          lt_self_iff_false, if_true, if_false,Nat.cast_add,Nat.cast_zero,Nat.cast_one,
          add_zero, zero_add,div_one, sub_zero, and_true, true_and, le_refl, ltinfo oxm, ltinfo (oxm.trans omu), ltinfo omu] at h
        unfold m at *
        constructor <;> linarith
  · rcases lt_trichotomy u m with oum | he | omu
    · simp only [win, List.forall_mem_cons,List.forall_mem_nil,and_true,true_and,List.nil_append,List.cons_append] at h
      simp (disch := assumption) only [sh,uniform_electoral_share,List.foldr_cons,
        List.foldr_nil,List.count_cons,List.count_nil,beq_iff_eq,mi1,ma0,mi,ma,
        lt_self_iff_false, if_true, if_false,Nat.cast_add,Nat.cast_zero,Nat.cast_one,
        add_zero, zero_add,div_one, sub_zero, and_true, true_and, le_refl, ltinfo oum, ltinfo (oum.trans omx), ltinfo omx] at h
      unfold m at *
      constructor <;> linarith
    · subst u
      simp only [win, List.forall_mem_cons,List.forall_mem_nil,and_true,true_and,List.nil_append,List.cons_append] at h
      simp (disch := assumption) only [sh,uniform_electoral_share,List.foldr_cons,
        List.foldr_nil,List.count_cons,List.count_nil,beq_iff_eq,mi1,ma0,mi,ma,
        lt_self_iff_false, if_true, if_false,Nat.cast_add,Nat.cast_zero,Nat.cast_one,
        add_zero, zero_add,div_one, sub_zero, and_true, true_and, le_refl, ltinfo omx] at h
      unfold m at *
      constructor <;> linarith
    · rcases lt_trichotomy u x with oux | he | oxu
      · simp only [win, List.forall_mem_cons,List.forall_mem_nil,and_true,true_and,List.nil_append,List.cons_append] at h
        simp (disch := assumption) only [sh,uniform_electoral_share,List.foldr_cons,
          List.foldr_nil,List.count_cons,List.count_nil,beq_iff_eq,mi1,ma0,mi,ma,
          lt_self_iff_false, if_true, if_false,Nat.cast_add,Nat.cast_zero,Nat.cast_one,
          add_zero, zero_add,div_one, sub_zero, and_true, true_and, le_refl, ltinfo omu, ltinfo (omu.trans oux), ltinfo oux] at h
        unfold m at *
        constructor <;> linarith
      · subst u
        simp only [win, List.forall_mem_cons,List.forall_mem_nil,and_true,true_and,List.nil_append,List.cons_append] at h
        simp (disch := assumption) only [sh,uniform_electoral_share,List.foldr_cons,
          List.foldr_nil,List.count_cons,List.count_nil,beq_iff_eq,mi1,ma0,mi,ma,
          lt_self_iff_false, if_true, if_false,Nat.cast_add,Nat.cast_zero,Nat.cast_one,
          add_zero, zero_add,div_one, sub_zero, and_true, true_and, le_refl, ltinfo omx] at h
        unfold m at *
        constructor <;> linarith
      · simp only [win, List.forall_mem_cons,List.forall_mem_nil,and_true,true_and,List.nil_append,List.cons_append] at h
        simp (disch := assumption) only [sh,uniform_electoral_share,List.foldr_cons,
          List.foldr_nil,List.count_cons,List.count_nil,beq_iff_eq,mi1,ma0,mi,ma,
          lt_self_iff_false, if_true, if_false,Nat.cast_add,Nat.cast_zero,Nat.cast_one,
          add_zero, zero_add,div_one, sub_zero, and_true, true_and, le_refl, ltinfo omx, ltinfo (omx.trans oxu), ltinfo oxu] at h
        unfold m at *
        constructor <;> linarith

lemma dup_low {ys : List ℝ} {v : ℝ} (hm : win ([m,m] ++ ys) m)
    (hv : win ([m,m] ++ ys) v) (mem : v ∈ ys) : value ([m,m] ++ ys) v < 1 := by
  have eq := le_antisymm (hv m (by simp)) (hm v (by simp [mem]))
  change sh (m::m::ys) m = sh (m::m::ys) v at eq
  rw [val_of_win hv]
  simp only [List.cons_append,List.nil_append,List.map_cons,eq,List.count_cons_self]
  rw [div_lt_iff₀ (by positivity)]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) ((ys.map (sh (m::m::ys))).count (sh (m::m::ys) v))]

def dup (xs : List ℝ) : Prop :=
    (win ([m,m] ++ xs) m ∧ (∀ x ∈ xs, win ([m,m] ++ xs) x) ∧
      ∀ z, choice z → value (([m,m] ++ xs) ++ [z]) z ≤ 0) ∨
    (∃ v, choice v ∧ win ([m,m] ++ (xs ++ [v])) m ∧
      (∀ x ∈ xs ++ [v], win ([m,m] ++ (xs ++ [v])) x) ∧
      ∀ z, choice z → value (([m,m] ++ xs) ++ [z]) z ≤ value ([m,m] ++ (xs ++ [v])) v)

lemma dup_no_solo {xs : List ℝ} (d : dup xs) (z : ℝ) (h : choice z) :
    ¬solo ([m,m] ++ xs) z := by
  intro sz
  have e := val_solo sz
  rcases d with ⟨_,_,w⟩ | ⟨v,_,hw,ws,w⟩
  · have t := w z h
    rw [e] at t
    norm_num at t
  · have l := dup_low hw (ws v (by simp)) (by simp)
    exact (not_le.mpr l) (e.ge.trans (w z h))

lemma dup_perm {xs ys : List ℝ} (d : dup xs) (p : xs.Perm ys) : dup ys := by
  have w {l r : List ℝ} (q : l.Perm r) {v : ℝ} (h : win l v) : win r v := by
    intro t ht
    rw [← perm q]
    exact h t (q.mem_iff.mpr ht)
  have a := p.append_left [m,m]
  rcases d with ⟨h,g,t⟩|⟨v,av,h,g,t⟩
  · exact .inl ⟨w a h,fun x hx => w a (g x (p.mem_iff.mpr hx)),fun z hz =>
      (val_perm (a.append_right [z]) z).ge.trans (t z hz)⟩
  · have b := p.append_right [v]
    have c := b.append_left [m,m]
    right
    refine ⟨v,av,w c h,fun x hx => w c (g x (b.mem_iff.mpr hx)),fun z hz => ?_⟩
    rw [← val_perm (a.append_right [z]),← val_perm c]
    exact t z hz

lemma span {x y : ℝ} (hx0 : 0 ≤ x) (oxm : x < m) (omy : m < y) (hy1 : y ≤ 1)
    (d : dup [x,y]) : False := by
  have hm0 := ml
  have hm1 := mr
  have hx1 := oxm.le.trans hm1
  have hy0 := hm0.trans omy.le
  rcases d with ⟨a,b,c⟩|⟨v,⟨hv0,hv1⟩,a,b,c⟩
  · have h := And.intro a (And.intro (b x (by simp)) (b y (by simp)))
    simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
    simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
      List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hm0 hy1 omy] at h
    clear a b
    unfold m at h
    have ex : x = 0 := by linarith
    have ey : y = 1 := by linarith
    subst x; subst y
    have h1 := c (3/4) (by norm_num [choice])
    norm_num [value,sh,uniform_electoral_share,m,min_def,max_def,List.count_cons] at h1
  · have h := And.intro a (And.intro (b x (by simp)) (And.intro (b y (by simp)) (b v (by simp))))
    clear c a b
    rcases lt_trichotomy v x with ovx | he | oxv
    · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hv0 hx1 ovx, between hv0 hm1 (ovx.trans oxm), between hv0 hy1 ((ovx.trans oxm).trans omy), between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hm0 hy1 omy] at h
      unfold m at *
      linarith
    · subst v
      simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hm0 hy1 omy] at h
      unfold m at *
      linarith
    · rcases lt_trichotomy v m with ovm | he | omv
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hv1 oxv, between hx0 hm1 (oxv.trans ovm), between hx0 hy1 ((oxv.trans ovm).trans omy), between hv0 hm1 ovm, between hv0 hy1 (ovm.trans omy), between hm0 hy1 omy] at h
        unfold m at *
        linarith
      · subst v
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hm0 hy1 omy] at h
        unfold m at *
        linarith
      · rcases lt_trichotomy v y with ovy | he | oyv
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hv1 (oxm.trans omv), between hx0 hy1 ((oxm.trans omv).trans ovy), between hm0 hv1 omv, between hm0 hy1 (omv.trans ovy), between hv0 hy1 ovy] at h
          unfold m at *
          linarith
        · subst v
          simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hm0 hy1 omy] at h
          unfold m at *
          linarith
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hx0 hv1 ((oxm.trans omy).trans oyv), between hm0 hy1 omy, between hm0 hv1 (omy.trans oyv), between hy0 hv1 oyv] at h
          unfold m at *
          linarith

lemma few (xs : List ℝ) (sz : xs.length ≤ 2) (bd : ∀ t ∈ xs, choice t) (d : dup xs) : False := by
  have hm0 := ml
  have hm1 := mr
  match xs with
  | [] =>
    let z : ℝ := 3/4
    have hz0 : 0 ≤ z := by unfold z; unfold m at *; linarith
    have hz1 : z ≤ 1 := by unfold z; unfold m at *; linarith
    have omz : m < z := by unfold z; unfold m at *; linarith
    apply dup_no_solo d z ⟨hz0,hz1⟩
    simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
    simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
      List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hm0 hz1 omz]
    unfold z
    unfold m at *
    repeat' apply And.intro
    all_goals linarith
  | [x] =>
    obtain ⟨hx0,hx1⟩ := bd x (by simp)
    rcases lt_trichotomy x m with oxm | he | omx
    · let z : ℝ := (3-2*x)/4
      have hz0 : 0 ≤ z := by unfold z; unfold m at *; linarith
      have hz1 : z ≤ 1 := by unfold z; unfold m at *; linarith
      have omz : m < z := by unfold z; unfold m at *; linarith
      apply dup_no_solo d z ⟨hz0,hz1⟩
      simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hz1 (oxm.trans omz), between hm0 hz1 omz]
      unfold z
      unfold m at *
      repeat' apply And.intro
      all_goals linarith
    · subst x
      let z : ℝ := 3/4
      have hz0 : 0 ≤ z := by unfold z; unfold m at *; linarith
      have hz1 : z ≤ 1 := by unfold z; unfold m at *; linarith
      have omz : m < z := by unfold z; unfold m at *; linarith
      apply dup_no_solo d z ⟨hz0,hz1⟩
      simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hm0 hz1 omz]
      unfold z
      unfold m at *
      repeat' apply And.intro
      all_goals linarith
    · let z : ℝ := (3-2*x)/4
      have hz0 : 0 ≤ z := by unfold z; unfold m at *; linarith
      have hz1 : z ≤ 1 := by unfold z; unfold m at *; linarith
      have ozm : z < m := by unfold z; unfold m at *; linarith
      apply dup_no_solo d z ⟨hz0,hz1⟩
      simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hz0 hm1 ozm, between hz0 hx1 (ozm.trans omx), between hm0 hx1 omx]
      unfold z
      unfold m at *
      repeat' apply And.intro
      all_goals linarith
  | [x,y] =>
    obtain ⟨hx0,hx1⟩ := bd x (by simp)
    obtain ⟨hy0,hy1⟩ := bd y (by simp)
    rcases lt_trichotomy x m with oxm | he | omx
    · rcases lt_trichotomy y x with oyx | he | oxy
      · let z : ℝ := (3-2*x)/4
        have hz0 : 0 ≤ z := by unfold z; unfold m at *; linarith
        have hz1 : z ≤ 1 := by unfold z; unfold m at *; linarith
        have omz : m < z := by unfold z; unfold m at *; linarith
        apply dup_no_solo d z ⟨hz0,hz1⟩
        simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hy0 hx1 oyx, between hy0 hm1 (oyx.trans oxm), between hy0 hz1 ((oyx.trans oxm).trans omz), between hx0 hm1 oxm, between hx0 hz1 (oxm.trans omz), between hm0 hz1 omz]
        unfold z
        unfold m at *
        repeat' apply And.intro
        all_goals linarith
      · subst y
        let z : ℝ := (3-2*x)/4
        have hz0 : 0 ≤ z := by unfold z; unfold m at *; linarith
        have hz1 : z ≤ 1 := by unfold z; unfold m at *; linarith
        have omz : m < z := by unfold z; unfold m at *; linarith
        apply dup_no_solo d z ⟨hz0,hz1⟩
        simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hz1 (oxm.trans omz), between hm0 hz1 omz]
        unfold z
        unfold m at *
        repeat' apply And.intro
        all_goals linarith
      · rcases lt_trichotomy y m with oym | he | omy
        · let z : ℝ := (3-2*y)/4
          have hz0 : 0 ≤ z := by unfold z; unfold m at *; linarith
          have hz1 : z ≤ 1 := by unfold z; unfold m at *; linarith
          have omz : m < z := by unfold z; unfold m at *; linarith
          apply dup_no_solo d z ⟨hz0,hz1⟩
          simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy, between hx0 hm1 (oxy.trans oym), between hx0 hz1 ((oxy.trans oym).trans omz), between hy0 hm1 oym, between hy0 hz1 (oym.trans omz), between hm0 hz1 omz]
          unfold z
          unfold m at *
          repeat' apply And.intro
          all_goals linarith
        · subst y
          let z : ℝ := (3-2*x)/4
          have hz0 : 0 ≤ z := by unfold z; unfold m at *; linarith
          have hz1 : z ≤ 1 := by unfold z; unfold m at *; linarith
          have omz : m < z := by unfold z; unfold m at *; linarith
          apply dup_no_solo d z ⟨hz0,hz1⟩
          simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hz1 (oxm.trans omz), between hm0 hz1 omz]
          unfold z
          unfold m at *
          repeat' apply And.intro
          all_goals linarith
        · exact span hx0 oxm omy hy1 d
    · subst x
      rcases lt_trichotomy y m with oym | he | omy
      · let z : ℝ := (3-2*y)/4
        have hz0 : 0 ≤ z := by unfold z; unfold m at *; linarith
        have hz1 : z ≤ 1 := by unfold z; unfold m at *; linarith
        have omz : m < z := by unfold z; unfold m at *; linarith
        apply dup_no_solo d z ⟨hz0,hz1⟩
        simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hy0 hm1 oym, between hy0 hz1 (oym.trans omz), between hm0 hz1 omz]
        unfold z
        unfold m at *
        repeat' apply And.intro
        all_goals linarith
      · subst y
        let z : ℝ := 3/4
        have hz0 : 0 ≤ z := by unfold z; unfold m at *; linarith
        have hz1 : z ≤ 1 := by unfold z; unfold m at *; linarith
        have omz : m < z := by unfold z; unfold m at *; linarith
        apply dup_no_solo d z ⟨hz0,hz1⟩
        simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hm0 hz1 omz]
        unfold z
        unfold m at *
        repeat' apply And.intro
        all_goals linarith
      · let z : ℝ := (3-2*y)/4
        have hz0 : 0 ≤ z := by unfold z; unfold m at *; linarith
        have hz1 : z ≤ 1 := by unfold z; unfold m at *; linarith
        have ozm : z < m := by unfold z; unfold m at *; linarith
        apply dup_no_solo d z ⟨hz0,hz1⟩
        simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hz0 hm1 ozm, between hz0 hy1 (ozm.trans omy), between hm0 hy1 omy]
        unfold z
        unfold m at *
        repeat' apply And.intro
        all_goals linarith
    · rcases lt_trichotomy y m with oym | he | omy
      · exact span hy0 oym omx hx1 (dup_perm d (List.Perm.swap y x []))
      · subst y
        let z : ℝ := (3-2*x)/4
        have hz0 : 0 ≤ z := by unfold z; unfold m at *; linarith
        have hz1 : z ≤ 1 := by unfold z; unfold m at *; linarith
        have ozm : z < m := by unfold z; unfold m at *; linarith
        apply dup_no_solo d z ⟨hz0,hz1⟩
        simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hz0 hm1 ozm, between hz0 hx1 (ozm.trans omx), between hm0 hx1 omx]
        unfold z
        unfold m at *
        repeat' apply And.intro
        all_goals linarith
      · rcases lt_trichotomy y x with oyx | he | oxy
        · let z : ℝ := (3-2*y)/4
          have hz0 : 0 ≤ z := by unfold z; unfold m at *; linarith
          have hz1 : z ≤ 1 := by unfold z; unfold m at *; linarith
          have ozm : z < m := by unfold z; unfold m at *; linarith
          apply dup_no_solo d z ⟨hz0,hz1⟩
          simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hz0 hm1 ozm, between hz0 hy1 (ozm.trans omy), between hz0 hx1 ((ozm.trans omy).trans oyx), between hm0 hy1 omy, between hm0 hx1 (omy.trans oyx), between hy0 hx1 oyx]
          unfold z
          unfold m at *
          repeat' apply And.intro
          all_goals linarith
        · subst y
          let z : ℝ := (3-2*x)/4
          have hz0 : 0 ≤ z := by unfold z; unfold m at *; linarith
          have hz1 : z ≤ 1 := by unfold z; unfold m at *; linarith
          have ozm : z < m := by unfold z; unfold m at *; linarith
          apply dup_no_solo d z ⟨hz0,hz1⟩
          simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hz0 hm1 ozm, between hz0 hx1 (ozm.trans omx), between hm0 hx1 omx]
          unfold z
          unfold m at *
          repeat' apply And.intro
          all_goals linarith
        · let z : ℝ := (3-2*x)/4
          have hz0 : 0 ≤ z := by unfold z; unfold m at *; linarith
          have hz1 : z ≤ 1 := by unfold z; unfold m at *; linarith
          have ozm : z < m := by unfold z; unfold m at *; linarith
          apply dup_no_solo d z ⟨hz0,hz1⟩
          simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hz0 hm1 ozm, between hz0 hx1 (ozm.trans omx), between hz0 hy1 ((ozm.trans omx).trans oxy), between hm0 hx1 omx, between hm0 hy1 (omx.trans oxy), between hx0 hy1 oxy]
          unfold z
          unfold m at *
          repeat' apply And.intro
          all_goals linarith
  | _ :: _ :: _ :: _ => simp at sz

end
end UEl

namespace UEl
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2400000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
lemma tri {x z t : ℝ} {ts : List ℝ}
    (hx : win (m :: x :: z :: t :: ts) x) (hz : win (m :: x :: z :: t :: ts) z)
    (ht : win (m :: x :: z :: t :: ts) t) :
    value (m :: x :: z :: t :: ts) z < 1/2 := by
  have e := le_antisymm (hz x (by simp)) (hx z (by simp))
  have f := le_antisymm (hz t (by simp)) (ht z (by simp))
  rw [val_of_win hz]
  simp only [List.map_cons,e,f,List.count_cons_self]
  rw [List.count_cons,List.count_cons_self,List.count_cons_self,List.count_cons_self]
  apply one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 2)
  norm_cast
  omega

lemma payoff_eq (t : Option ℝ) (l : List (Option ℝ)) :
    uniform_electoral_payoff t l = score (positions l) t := by cases t <;> rfl

lemma value_lt {x u : ℝ} (h : win [m,x,u] x) (hu : win [m,x,u] u) :
    value [m,x,u] u < 1 := val_pair (xs:=[m]) h hu

lemma no_earlier {n : ℕ} {σ : List (Option ℝ) → Option ℝ}
    (hs : is_uniform_electoral_spe n σ) (k : ℕ) (h : List (Option ℝ))
    (hv : valid h) (eq : h.length + (k+1) = n) (hk : k ≤ 2)
    {x : ℝ} (hx : choice x) (xm : x ≠ m) (loc : positions h = [m,x])
    (hxwin : win (positions (sequential_electoral_play σ (k+1) h)) x) : False := by
  obtain ⟨y,vy,cy,gy,gy'⟩ := uniform_electoral_five_opposite_reply hx xm
  obtain ⟨v,o⟩ := hs h (by omega) hv
  have h1 := o (some y) vy
  rw [show n - (h.length+1) = k by omega] at h1
  obtain ⟨ys,p,q⟩ := play_rest hs k _ (playable hv (a:=some y) vy) (by simp; omega)
  obtain ⟨zs,r,s⟩ := play_rest hs k _ (playable hv v) (by simp; omega)
  rw [pos_add,loc] at p q r s
  have e := uniform_electoral_five_opposite_reply_deterrence cy q hk
  subst ys
  change win (positions (sequential_electoral_play σ k (h ++ [σ h]))) x at hxwin
  rw [r] at hxwin
  rw [payoff_eq,p,payoff_eq,r,List.append_nil] at h1
  cases a : σ h with
  | none =>
    rw [a] at h1
    exact (by norm_num : ¬ (1:ℝ)/2 ≤ 0) (gy.trans h1)
  | some z =>
    rw [a] at h1 hxwin s v
    change choice z at v
    change value [m,x,y] y ≤ value (m::x::z::zs) z at h1
    change win (m::x::z::zs) x at hxwin
    have hz := val_win ((by norm_num : (0:ℝ) ≤ 1/2).trans (gy.trans h1))
    cases zs with
    | nil =>
      have close := middle hx xm v hxwin
      exact (not_le.mpr (value_lt hxwin hz)) ((gy' close).ge.trans h1)
    | cons t ts =>
      have wt : win (m::x::z::t::ts) t := s.wins t (by simp)
      exact (not_le.mpr (tri hxwin hz wt)) (gy.trans h1)

lemma no_twin {n : ℕ} {σ : List (Option ℝ) → Option ℝ}
    (hs : is_uniform_electoral_spe n σ) (k : ℕ) (h : List (Option ℝ))
    (hv : valid h) (eq : h.length + (k+1) = n) (hk : k ≤ 2)
    (loc : positions h = [m,m])
    (hm : win (positions (sequential_electoral_play σ (k+1) h)) m) : False := by
  obtain ⟨ys,e,r⟩ := play_rest hs (k+1) h hv eq
  rw [loc] at e r
  rw [e] at hm
  have sz := r.size
  rcases r.last (by omega) with ⟨lt,b⟩ | ⟨ps,v,eq',b⟩
  · exact few ys (by omega) r.bounds (.inl ⟨hm,r.wins,b⟩)
  · subst ys
    rw [List.length_append,List.length_singleton] at sz
    exact few ps (by omega) (fun t ht => r.bounds _ (by simp [ht]))
      (.inr ⟨v,r.bounds _ (by simp),hm,r.wins,b⟩)

lemma pass {n : ℕ} {σ : List (Option ℝ) → Option ℝ}
    (hs : is_uniform_electoral_spe n σ) (h : List (Option ℝ))
    (hv : valid h) (lo : h.length+2 ≤ n) (hi : n ≤ h.length+4)
    (loc : positions h = [m]) : σ h = none := by
  have nn := uniform_electoral_spe_nonnegative hs h (by omega) hv
  have va := (hs h (by omega) hv).1
  let k := n - (h.length+2)
  have eq : n - h.length = (k+1)+1 := by unfold k; omega
  rw [eq,payoff_eq] at nn
  change 0 ≤ score (positions (sequential_electoral_play σ (k+1) (h ++ [σ h]))) (σ h) at nn
  cases a : σ h with
  | none => rfl
  | some x =>
    exfalso
    rw [a] at nn va
    have w := val_win nn
    have e : (h ++ [some x]).length + (k+1) = n := by simp;unfold k;omega
    have c : k ≤ 2 := by unfold k;omega
    have l : positions (h ++ [some x]) = [m,x] := by rw [pos_add,loc];rfl
    by_cases z : x = m
    · subst x
      exact no_twin hs k _ (playable hv va) e c l w
    · exact no_earlier hs k _ (playable hv va) e c va z l w

lemma forced {σ : List (Option ℝ) → Option ℝ} (hs : is_uniform_electoral_spe 5 σ) :
    sequential_electoral_play σ 4 [some m] = [some m, none, none, none, some m] := by
  have a := pass hs [some m] (by simp [valid,is_valid_candidate_action,m];norm_num)
    (by decide) (by decide) rfl
  have b := pass hs [some m,none] (by simp [valid,is_valid_candidate_action,m];norm_num)
    (by decide) (by decide) rfl
  have c := pass hs [some m,none,none] (by simp [valid,is_valid_candidate_action,m];norm_num)
    (by decide) (by decide) rfl
  have d : σ [some m,none,none,none] = some m := uniform_electoral_five_last_response hs
  simp only [sequential_electoral_play,Function.iterate_succ_apply,Function.iterate_zero_apply,
    a,b,c,d,List.cons_append,List.nil_append]

end UEl

theorem uniform_electoral_five_forced_median_continuation {σ : List (Option ℝ) → Option ℝ}
    (hs : is_uniform_electoral_spe 5 σ) :
    sequential_electoral_play σ 4 [some (1/2)] =
      [some (1/2), none, none, none, some (1/2)] := UEl.forced hs
