import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsUniformElectoralSpe
import AFTD.Kb.GameTheoryEconomics.IsValidCandidateAction
import AFTD.Kb.GameTheoryEconomics.UniformElectoralPayoff
import AFTD.Kb.GameTheoryEconomics.UniformElectoralShare
import AFTD.Kb.GameTheoryEconomics.SequentialElectoralPlay
import AFTD.Kb.GameTheoryEconomics.UniformElectoralFiveOppositeReply
import AFTD.Kb.GameTheoryEconomics.UniformElectoralSpeNonnegative
import AFTD.Kb.Tcs.G

/-!
# uniform_electoral_five_opposite_reply_deterrence

Topic: equilibria   Node: 979ab9adb71c

Provenance: helper lemma. OP-3782. Uniform version of the election in arXiv:2612.23214, Section 2 and Section 4.5, Remark 3. Its nonuniform five-player example excludes this outcome. It leaves the uniform question open. This is part of an existence proof for the median outcome. Exact checks of candidate replies in experiments 66994 and 66995 motivated the proof.

Let x,y be positions satisfying the opposite reply relation in either order, and start with entrants at 1/2, x, y. For at most two further moves let ys be the list of additional entrants in order, of length at most the number k of moves. Assume all their positions are valid and each additional entrant has maximal vote share in the final list. If k is positive, either ys has length below k and every additional entry after that list pays at most zero, or ys is nonempty and its last entrant has no profitable deviation to any valid position. Then ys is empty.
-/

namespace UEl
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2400000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
def score (xs : List ℝ) : Option ℝ → ℝ
  | none => 0
  | some t => value xs t

abbrev positions (h : List (Option ℝ)) := h.filterMap id
abbrev valid (h : List (Option ℝ)) := ∀ a ∈ h, is_valid_candidate_action a

structure Rest (xs : List ℝ) (k : ℕ) (ys : List ℝ) : Prop where
  size : ys.length ≤ k
  bounds : ∀ x ∈ ys, choice x
  wins : ∀ x ∈ ys, win (xs ++ ys) x
  last : 0 < k →
    (ys.length < k ∧ ∀ z, choice z → value ((xs ++ ys) ++ [z]) z ≤ 0) ∨
    ∃ ps v, ys = ps ++ [v] ∧
      ∀ z, choice z → value ((xs ++ ps) ++ [z]) z ≤ value (xs ++ ys) v

lemma rest_perm {xs ts ys : List ℝ} {k : ℕ} (p : xs.Perm ts) (r : Rest xs k ys) :
    Rest ts k ys := by
  refine ⟨r.size,r.bounds,?_,?_⟩
  · intro x hx t ht
    have q := p.append_right ys
    rw [← perm q]
    exact r.wins x hx t (q.mem_iff.mpr ht)
  intro hk
  rcases r.last hk with ⟨l,h⟩|⟨ps,v,e,h⟩
  · left
    refine ⟨l,fun z hz => ?_⟩
    rw [← val_perm ((p.append_right ys).append_right [z])]
    exact h z hz
  · right
    refine ⟨ps,v,e,fun z hz => ?_⟩
    rw [← val_perm ((p.append_right ps).append_right [z]),← val_perm (p.append_right ys)]
    exact h z hz

lemma pos_add (h : List (Option ℝ)) (a : Option ℝ) :
    positions (h ++ [a]) = positions h ++ a.toList := by
  cases a <;> simp [positions]

lemma playable {h : List (Option ℝ)} (hh : valid h) {a : Option ℝ}
    (ha : is_valid_candidate_action a) : valid (h ++ [a]) := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact hh t ht
  rw [List.mem_singleton.mp ht]
  exact ha

lemma play_rest {n : ℕ} {σ : List (Option ℝ) → Option ℝ}
    (hs : is_uniform_electoral_spe n σ) (k : ℕ) (h : List (Option ℝ))
    (hv : valid h) (eq : h.length + k = n) :
    ∃ ys, positions (sequential_electoral_play σ k h) = positions h ++ ys ∧
      Rest (positions h) k ys := by
  induction k generalizing h with
  | zero =>
    refine ⟨[],by simp [sequential_electoral_play],⟨?_,?_,?_,?_⟩⟩
    all_goals simp
  | succ k ih =>
    obtain ⟨val,opt⟩ := hs h (by omega) hv
    have nn := uniform_electoral_spe_nonnegative hs h (by omega) hv
    rw [show n - h.length = k+1 by omega] at nn
    rw [show n - (h.length + 1) = k by omega] at opt
    have step : sequential_electoral_play σ (k+1) h =
        sequential_electoral_play σ k (h ++ [σ h]) := rfl
    obtain ⟨ys,o,r⟩ := ih _ (playable hv val) (by simp; omega)
    rw [pos_add] at o r
    have toS (t : Option ℝ) (l : List (Option ℝ)) :
        uniform_electoral_payoff t l = score (positions l) t := by cases t <;> rfl
    rw [step,toS,o] at nn
    refine ⟨(σ h).toList ++ ys,by rw [step,o,List.append_assoc],?_⟩
    constructor
    · have s := r.size
      rw [List.length_append]
      cases σ h <;> simp <;> omega
    · intro t ht
      rcases List.mem_append.mp ht with ht|ht
      · cases eq' : σ h with
        | none => simp [eq'] at ht
        | some u => simp [eq'] at ht; rw [ht]; rw [eq'] at val; exact val
      · exact r.bounds t ht
    · intro t ht
      rw [← List.append_assoc]
      rcases List.mem_append.mp ht with ht|ht
      · cases eq' : σ h with
        | none => simp [eq'] at ht
        | some u =>
          simp [eq'] at ht
          rw [ht]
          rw [eq'] at nn
          exact val_win nn
      · exact r.wins t ht
    · intro _
      by_cases hk : 0 < k
      · rcases r.last hk with ⟨sz,lo⟩|⟨ps,v,e,lo⟩
        · left
          refine ⟨?_,fun z hz => ?_⟩
          · rw [List.length_append]
            cases σ h <;> simp <;> omega
          rw [← List.append_assoc (positions h)]
          exact lo z hz
        · right
          refine ⟨(σ h).toList ++ ps,v,by rw [List.append_assoc,e],fun z hz => ?_⟩
          rw [← List.append_assoc (positions h),← List.append_assoc (positions h)]
          exact lo z hz
      · have ek : k = 0 := by omega
        subst k
        have ey := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero r.size)
        subst ys
        have last (z : ℝ) (hz : choice z) := opt (some z) hz
        simp only [sequential_electoral_play,Function.iterate_zero, id_eq,toS,pos_add,
          score,Option.toList_some] at last
        cases eq' : σ h with
        | none =>
          left
          simp only [eq',Option.toList_none,score,List.nil_append,List.append_nil] at last ⊢
          exact ⟨by decide,last⟩
        | some v =>
          right
          refine ⟨[],v,rfl,?_⟩
          simpa only [eq',Option.toList_some,score,List.append_nil] using last

lemma no_single {x y u : ℝ} (c : counter x y) (hu : 0 ≤ u ∧ u ≤ 1) :
    ¬ win [m,x,y,u] u := by
  intro h
  obtain ⟨hx0,oxm,omy,hy1,hg⟩ := c
  obtain ⟨hu0,hu1⟩ := hu
  have hm0 := ml
  have hm1 := mr
  have hx1 := oxm.le.trans hm1
  have hy0 := hm0.trans omy.le
  unfold good at hg
  rcases lt_trichotomy u x with oux | he | oxu
  · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
    simp (disch := assumption) only [sh5,sh4,sh3,lower,upper,
      List.count_cons,List.count_nil,beq_iff_eq,mi1,ma0,mi,ma,
      lt_self_iff_false, if_true, if_false,Nat.cast_add,Nat.cast_zero,Nat.cast_one,
      add_zero, zero_add,div_one, sub_zero, and_true, true_and, le_refl, ltinfo oux, ltinfo (oux.trans oxm), ltinfo ((oux.trans oxm).trans omy), ltinfo oxm, ltinfo (oxm.trans omy), ltinfo omy] at h
    unfold m at *
    rcases hg with h1|h1|h1|h1 <;> linarith
  · subst u
    simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
    simp (disch := assumption) only [sh5,sh4,sh3,lower,upper,
      List.count_cons,List.count_nil,beq_iff_eq,mi1,ma0,mi,ma,
      lt_self_iff_false, if_true, if_false,Nat.cast_add,Nat.cast_zero,Nat.cast_one,
      add_zero, zero_add,div_one, sub_zero, and_true, true_and, le_refl, ltinfo oxm, ltinfo (oxm.trans omy), ltinfo omy] at h
    unfold m at *
    rcases hg with h1|h1|h1|h1 <;> linarith
  · rcases lt_trichotomy u m with oum | he | omu
    · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp (disch := assumption) only [sh5,sh4,sh3,lower,upper,
        List.count_cons,List.count_nil,beq_iff_eq,mi1,ma0,mi,ma,
        lt_self_iff_false, if_true, if_false,Nat.cast_add,Nat.cast_zero,Nat.cast_one,
        add_zero, zero_add,div_one, sub_zero, and_true, true_and, le_refl, ltinfo oxu, ltinfo (oxu.trans oum), ltinfo ((oxu.trans oum).trans omy), ltinfo oum, ltinfo (oum.trans omy), ltinfo omy] at h
      unfold m at *
      rcases hg with h1|h1|h1|h1 <;> linarith
    · subst u
      simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp (disch := assumption) only [sh5,sh4,sh3,lower,upper,
        List.count_cons,List.count_nil,beq_iff_eq,mi1,ma0,mi,ma,
        lt_self_iff_false, if_true, if_false,Nat.cast_add,Nat.cast_zero,Nat.cast_one,
        add_zero, zero_add,div_one, sub_zero, and_true, true_and, le_refl, ltinfo oxm, ltinfo (oxm.trans omy), ltinfo omy] at h
      unfold m at *
      rcases hg with h1|h1|h1|h1 <;> linarith
    · rcases lt_trichotomy u y with ouy | he | oyu
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp (disch := assumption) only [sh5,sh4,sh3,lower,upper,
          List.count_cons,List.count_nil,beq_iff_eq,mi1,ma0,mi,ma,
          lt_self_iff_false, if_true, if_false,Nat.cast_add,Nat.cast_zero,Nat.cast_one,
          add_zero, zero_add,div_one, sub_zero, and_true, true_and, le_refl, ltinfo oxm, ltinfo (oxm.trans omu), ltinfo ((oxm.trans omu).trans ouy), ltinfo omu, ltinfo (omu.trans ouy), ltinfo ouy] at h
        unfold m at *
        rcases hg with h1|h1|h1|h1 <;> linarith
      · subst u
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp (disch := assumption) only [sh5,sh4,sh3,lower,upper,
          List.count_cons,List.count_nil,beq_iff_eq,mi1,ma0,mi,ma,
          lt_self_iff_false, if_true, if_false,Nat.cast_add,Nat.cast_zero,Nat.cast_one,
          add_zero, zero_add,div_one, sub_zero, and_true, true_and, le_refl, ltinfo oxm, ltinfo (oxm.trans omy), ltinfo omy] at h
        unfold m at *
        rcases hg with h1|h1|h1|h1 <;> linarith
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp (disch := assumption) only [sh5,sh4,sh3,lower,upper,
          List.count_cons,List.count_nil,beq_iff_eq,mi1,ma0,mi,ma,
          lt_self_iff_false, if_true, if_false,Nat.cast_add,Nat.cast_zero,Nat.cast_one,
          add_zero, zero_add,div_one, sub_zero, and_true, true_and, le_refl, ltinfo oxm, ltinfo (oxm.trans omy), ltinfo ((oxm.trans omy).trans oyu), ltinfo omy, ltinfo (omy.trans oyu), ltinfo oyu] at h
        unfold m at *
        rcases hg with h1|h1|h1|h1 <;> linarith

lemma pair_0 {x y u v : ℝ} (c : counter x y)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (oux : u < x) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (h : win [m,x,y,u,v] u ∧ win [m,x,y,u,v] v)
    (hl : ∀ z : ℝ, 0 ≤ z ∧ z ≤ 1 → ¬solo [m,x,y,u] z) : False := by
  obtain ⟨hx0,oxm,omy,hy1,hg⟩ := c
  have hm0 := ml
  have hm1 := mr
  have hx1 := oxm.le.trans hm1
  have hy0 := hm0.trans omy.le
  unfold good at hg
  rcases lt_trichotomy v u with ovu | he | ouv
  · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
    simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
      List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hv0 hu1 ovu, between hv0 hx1 (ovu.trans oux), between hv0 hm1 ((ovu.trans oux).trans oxm), between hv0 hy1 (((ovu.trans oux).trans oxm).trans omy), between hu0 hx1 oux, between hu0 hm1 (oux.trans oxm), between hu0 hy1 ((oux.trans oxm).trans omy), between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hm0 hy1 omy] at h
    clear hl
    unfold m at *
    first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
  · subst v
    simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
    simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
      List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hm1 (oux.trans oxm), between hu0 hy1 ((oux.trans oxm).trans omy), between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hm0 hy1 omy] at h
    clear hl
    unfold m at *
    first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
  · rcases lt_trichotomy v x with ovx | he | oxv
    · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hv1 ouv, between hu0 hx1 (ouv.trans ovx), between hu0 hm1 ((ouv.trans ovx).trans oxm), between hu0 hy1 (((ouv.trans ovx).trans oxm).trans omy), between hv0 hx1 ovx, between hv0 hm1 (ovx.trans oxm), between hv0 hy1 ((ovx.trans oxm).trans omy), between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hm0 hy1 omy] at h
      clear hl
      unfold m at *
      first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
    · subst v
      simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hm1 (oux.trans oxm), between hu0 hy1 ((oux.trans oxm).trans omy), between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hm0 hy1 omy] at h
      clear hl
      unfold m at *
      first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
    · rcases lt_trichotomy v m with ovm | he | omv
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hv1 (oux.trans oxv), between hu0 hm1 ((oux.trans oxv).trans ovm), between hu0 hy1 (((oux.trans oxv).trans ovm).trans omy), between hx0 hv1 oxv, between hx0 hm1 (oxv.trans ovm), between hx0 hy1 ((oxv.trans ovm).trans omy), between hv0 hm1 ovm, between hv0 hy1 (ovm.trans omy), between hm0 hy1 omy] at h
        clear hl
        unfold m at *
        first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
      · subst v
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hm1 (oux.trans oxm), between hu0 hy1 ((oux.trans oxm).trans omy), between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hm0 hy1 omy] at h
        clear hl
        unfold m at *
        first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
      · rcases lt_trichotomy v y with ovy | he | oyv
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hm1 (oux.trans oxm), between hu0 hv1 ((oux.trans oxm).trans omv), between hu0 hy1 (((oux.trans oxm).trans omv).trans ovy), between hx0 hm1 oxm, between hx0 hv1 (oxm.trans omv), between hx0 hy1 ((oxm.trans omv).trans ovy), between hm0 hv1 omv, between hm0 hy1 (omv.trans ovy), between hv0 hy1 ovy] at h
          clear hl
          unfold m at *
          first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
        · subst v
          simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hm1 (oux.trans oxm), between hu0 hy1 ((oux.trans oxm).trans omy), between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hm0 hy1 omy] at h
          let z : ℝ := (1+3*y)/4
          have hz0 : 0 ≤ z := by unfold z; linarith
          have hz1 : z ≤ 1 := by unfold z; linarith
          have oyz : y < z := by unfold z; unfold m at *; linarith
          apply hl z ⟨hz0,hz1⟩
          simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hm1 (oux.trans oxm), between hu0 hy1 ((oux.trans oxm).trans omy), between hu0 hz1 (((oux.trans oxm).trans omy).trans oyz), between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hx0 hz1 ((oxm.trans omy).trans oyz), between hm0 hy1 omy, between hm0 hz1 (omy.trans oyz), between hy0 hz1 oyz]
          unfold z
          unfold m at *
          repeat' apply And.intro
          all_goals linarith
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hm1 (oux.trans oxm), between hu0 hy1 ((oux.trans oxm).trans omy), between hu0 hv1 (((oux.trans oxm).trans omy).trans oyv), between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hx0 hv1 ((oxm.trans omy).trans oyv), between hm0 hy1 omy, between hm0 hv1 (omy.trans oyv), between hy0 hv1 oyv] at h
          let z : ℝ := (v+y)/2
          have hz0 : 0 ≤ z := by unfold z; linarith
          have hz1 : z ≤ 1 := by unfold z; linarith
          have oyz : y < z := by unfold z; unfold m at *; linarith
          apply hl z ⟨hz0,hz1⟩
          simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hm1 (oux.trans oxm), between hu0 hy1 ((oux.trans oxm).trans omy), between hu0 hz1 (((oux.trans oxm).trans omy).trans oyz), between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hx0 hz1 ((oxm.trans omy).trans oyz), between hm0 hy1 omy, between hm0 hz1 (omy.trans oyz), between hy0 hz1 oyz]
          unfold z
          unfold m at *
          repeat' apply And.intro
          all_goals linarith

lemma pair_1 {x y v : ℝ} (c : counter x y)
     (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (h : win [m,x,y,x,v] x ∧ win [m,x,y,x,v] v)
    (hl : ∀ z : ℝ, 0 ≤ z ∧ z ≤ 1 → ¬solo [m,x,y,x] z) : False := by
  obtain ⟨hx0,oxm,omy,hy1,hg⟩ := c
  have hm0 := ml
  have hm1 := mr
  have hx1 := oxm.le.trans hm1
  have hy0 := hm0.trans omy.le
  unfold good at hg
  rcases lt_trichotomy v x with ovx | he | oxv
  · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
    simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
      List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hv0 hx1 ovx, between hv0 hm1 (ovx.trans oxm), between hv0 hy1 ((ovx.trans oxm).trans omy), between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hm0 hy1 omy] at h
    clear hl
    unfold m at *
    first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
  · subst v
    simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
    simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
      List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hm0 hy1 omy] at h
    clear hl
    unfold m at *
    first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
  · rcases lt_trichotomy v m with ovm | he | omv
    · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hv1 oxv, between hx0 hm1 (oxv.trans ovm), between hx0 hy1 ((oxv.trans ovm).trans omy), between hv0 hm1 ovm, between hv0 hy1 (ovm.trans omy), between hm0 hy1 omy] at h
      clear hl
      unfold m at *
      first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
    · subst v
      simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hm0 hy1 omy] at h
      clear hl
      unfold m at *
      first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
    · rcases lt_trichotomy v y with ovy | he | oyv
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hv1 (oxm.trans omv), between hx0 hy1 ((oxm.trans omv).trans ovy), between hm0 hv1 omv, between hm0 hy1 (omv.trans ovy), between hv0 hy1 ovy] at h
        clear hl
        unfold m at *
        first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
      · subst v
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hm0 hy1 omy] at h
        let z : ℝ := (1+3*y)/4
        have hz0 : 0 ≤ z := by unfold z; linarith
        have hz1 : z ≤ 1 := by unfold z; linarith
        have oyz : y < z := by unfold z; unfold m at *; linarith
        apply hl z ⟨hz0,hz1⟩
        simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hx0 hz1 ((oxm.trans omy).trans oyz), between hm0 hy1 omy, between hm0 hz1 (omy.trans oyz), between hy0 hz1 oyz]
        unfold z
        unfold m at *
        repeat' apply And.intro
        all_goals linarith
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hx0 hv1 ((oxm.trans omy).trans oyv), between hm0 hy1 omy, between hm0 hv1 (omy.trans oyv), between hy0 hv1 oyv] at h
        let z : ℝ := (v+y)/2
        have hz0 : 0 ≤ z := by unfold z; linarith
        have hz1 : z ≤ 1 := by unfold z; linarith
        have oyz : y < z := by unfold z; unfold m at *; linarith
        apply hl z ⟨hz0,hz1⟩
        simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hx0 hz1 ((oxm.trans omy).trans oyz), between hm0 hy1 omy, between hm0 hz1 (omy.trans oyz), between hy0 hz1 oyz]
        unfold z
        unfold m at *
        repeat' apply And.intro
        all_goals linarith

lemma pair_2 {x y u v : ℝ} (c : counter x y)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (oxu : x < u) (oum : u < m) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (h : win [m,x,y,u,v] u ∧ win [m,x,y,u,v] v)
    (hl : ∀ z : ℝ, 0 ≤ z ∧ z ≤ 1 → ¬solo [m,x,y,u] z) : False := by
  obtain ⟨hx0,oxm,omy,hy1,hg⟩ := c
  have hm0 := ml
  have hm1 := mr
  have hx1 := oxm.le.trans hm1
  have hy0 := hm0.trans omy.le
  unfold good at hg
  rcases lt_trichotomy v x with ovx | he | oxv
  · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
    simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
      List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hv0 hx1 ovx, between hv0 hu1 (ovx.trans oxu), between hv0 hm1 ((ovx.trans oxu).trans oum), between hv0 hy1 (((ovx.trans oxu).trans oum).trans omy), between hx0 hu1 oxu, between hx0 hm1 (oxu.trans oum), between hx0 hy1 ((oxu.trans oum).trans omy), between hu0 hm1 oum, between hu0 hy1 (oum.trans omy), between hm0 hy1 omy] at h
    clear hl
    unfold m at *
    first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
  · subst v
    simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
    simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
      List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hu1 oxu, between hx0 hm1 (oxu.trans oum), between hx0 hy1 ((oxu.trans oum).trans omy), between hu0 hm1 oum, between hu0 hy1 (oum.trans omy), between hm0 hy1 omy] at h
    clear hl
    unfold m at *
    first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
  · rcases lt_trichotomy v u with ovu | he | ouv
    · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hv1 oxv, between hx0 hu1 (oxv.trans ovu), between hx0 hm1 ((oxv.trans ovu).trans oum), between hx0 hy1 (((oxv.trans ovu).trans oum).trans omy), between hv0 hu1 ovu, between hv0 hm1 (ovu.trans oum), between hv0 hy1 ((ovu.trans oum).trans omy), between hu0 hm1 oum, between hu0 hy1 (oum.trans omy), between hm0 hy1 omy] at h
      clear hl
      unfold m at *
      first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
    · subst v
      simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hu1 oxu, between hx0 hm1 (oxu.trans oum), between hx0 hy1 ((oxu.trans oum).trans omy), between hu0 hm1 oum, between hu0 hy1 (oum.trans omy), between hm0 hy1 omy] at h
      clear hl
      unfold m at *
      first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
    · rcases lt_trichotomy v m with ovm | he | omv
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hu1 oxu, between hx0 hv1 (oxu.trans ouv), between hx0 hm1 ((oxu.trans ouv).trans ovm), between hx0 hy1 (((oxu.trans ouv).trans ovm).trans omy), between hu0 hv1 ouv, between hu0 hm1 (ouv.trans ovm), between hu0 hy1 ((ouv.trans ovm).trans omy), between hv0 hm1 ovm, between hv0 hy1 (ovm.trans omy), between hm0 hy1 omy] at h
        clear hl
        unfold m at *
        first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
      · subst v
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hu1 oxu, between hx0 hm1 (oxu.trans oum), between hx0 hy1 ((oxu.trans oum).trans omy), between hu0 hm1 oum, between hu0 hy1 (oum.trans omy), between hm0 hy1 omy] at h
        clear hl
        unfold m at *
        first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
      · rcases lt_trichotomy v y with ovy | he | oyv
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hu1 oxu, between hx0 hm1 (oxu.trans oum), between hx0 hv1 ((oxu.trans oum).trans omv), between hx0 hy1 (((oxu.trans oum).trans omv).trans ovy), between hu0 hm1 oum, between hu0 hv1 (oum.trans omv), between hu0 hy1 ((oum.trans omv).trans ovy), between hm0 hv1 omv, between hm0 hy1 (omv.trans ovy), between hv0 hy1 ovy] at h
          clear hl
          unfold m at *
          first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
        · subst v
          simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hu1 oxu, between hx0 hm1 (oxu.trans oum), between hx0 hy1 ((oxu.trans oum).trans omy), between hu0 hm1 oum, between hu0 hy1 (oum.trans omy), between hm0 hy1 omy] at h
          clear hl
          unfold m at *
          first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hu1 oxu, between hx0 hm1 (oxu.trans oum), between hx0 hy1 ((oxu.trans oum).trans omy), between hx0 hv1 (((oxu.trans oum).trans omy).trans oyv), between hu0 hm1 oum, between hu0 hy1 (oum.trans omy), between hu0 hv1 ((oum.trans omy).trans oyv), between hm0 hy1 omy, between hm0 hv1 (omy.trans oyv), between hy0 hv1 oyv] at h
          clear hl
          unfold m at *
          first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith

lemma pair_3 {x y v : ℝ} (c : counter x y)
     (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (h : win [m,x,y,m,v] m ∧ win [m,x,y,m,v] v)
    (hl : ∀ z : ℝ, 0 ≤ z ∧ z ≤ 1 → ¬solo [m,x,y,m] z) : False := by
  obtain ⟨hx0,oxm,omy,hy1,hg⟩ := c
  have hm0 := ml
  have hm1 := mr
  have hx1 := oxm.le.trans hm1
  have hy0 := hm0.trans omy.le
  unfold good at hg
  rcases lt_trichotomy v x with ovx | he | oxv
  · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
    simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
      List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hv0 hx1 ovx, between hv0 hm1 (ovx.trans oxm), between hv0 hy1 ((ovx.trans oxm).trans omy), between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hm0 hy1 omy] at h
    clear hl
    unfold m at *
    first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
  · subst v
    simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
    simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
      List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hm0 hy1 omy] at h
    clear hl
    unfold m at *
    first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
  · rcases lt_trichotomy v m with ovm | he | omv
    · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hv1 oxv, between hx0 hm1 (oxv.trans ovm), between hx0 hy1 ((oxv.trans ovm).trans omy), between hv0 hm1 ovm, between hv0 hy1 (ovm.trans omy), between hm0 hy1 omy] at h
      clear hl
      unfold m at *
      first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
    · subst v
      simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hm0 hy1 omy] at h
      clear hl
      unfold m at *
      first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
    · rcases lt_trichotomy v y with ovy | he | oyv
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hv1 (oxm.trans omv), between hx0 hy1 ((oxm.trans omv).trans ovy), between hm0 hv1 omv, between hm0 hy1 (omv.trans ovy), between hv0 hy1 ovy] at h
        clear hl
        unfold m at *
        first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
      · subst v
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hm0 hy1 omy] at h
        clear hl
        unfold m at *
        first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hx0 hv1 ((oxm.trans omy).trans oyv), between hm0 hy1 omy, between hm0 hv1 (omy.trans oyv), between hy0 hv1 oyv] at h
        clear hl
        unfold m at *
        first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith

lemma pair_4 {x y u v : ℝ} (c : counter x y)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (omu : m < u) (ouy : u < y) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (h : win [m,x,y,u,v] u ∧ win [m,x,y,u,v] v)
    (hl : ∀ z : ℝ, 0 ≤ z ∧ z ≤ 1 → ¬solo [m,x,y,u] z) : False := by
  obtain ⟨hx0,oxm,omy,hy1,hg⟩ := c
  have hm0 := ml
  have hm1 := mr
  have hx1 := oxm.le.trans hm1
  have hy0 := hm0.trans omy.le
  unfold good at hg
  rcases lt_trichotomy v x with ovx | he | oxv
  · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
    simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
      List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hv0 hx1 ovx, between hv0 hm1 (ovx.trans oxm), between hv0 hu1 ((ovx.trans oxm).trans omu), between hv0 hy1 (((ovx.trans oxm).trans omu).trans ouy), between hx0 hm1 oxm, between hx0 hu1 (oxm.trans omu), between hx0 hy1 ((oxm.trans omu).trans ouy), between hm0 hu1 omu, between hm0 hy1 (omu.trans ouy), between hu0 hy1 ouy] at h
    clear hl
    unfold m at *
    first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
  · subst v
    simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
    simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
      List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hu1 (oxm.trans omu), between hx0 hy1 ((oxm.trans omu).trans ouy), between hm0 hu1 omu, between hm0 hy1 (omu.trans ouy), between hu0 hy1 ouy] at h
    clear hl
    unfold m at *
    first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
  · rcases lt_trichotomy v m with ovm | he | omv
    · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hv1 oxv, between hx0 hm1 (oxv.trans ovm), between hx0 hu1 ((oxv.trans ovm).trans omu), between hx0 hy1 (((oxv.trans ovm).trans omu).trans ouy), between hv0 hm1 ovm, between hv0 hu1 (ovm.trans omu), between hv0 hy1 ((ovm.trans omu).trans ouy), between hm0 hu1 omu, between hm0 hy1 (omu.trans ouy), between hu0 hy1 ouy] at h
      clear hl
      unfold m at *
      first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
    · subst v
      simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hu1 (oxm.trans omu), between hx0 hy1 ((oxm.trans omu).trans ouy), between hm0 hu1 omu, between hm0 hy1 (omu.trans ouy), between hu0 hy1 ouy] at h
      clear hl
      unfold m at *
      first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
    · rcases lt_trichotomy v u with ovu | he | ouv
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hv1 (oxm.trans omv), between hx0 hu1 ((oxm.trans omv).trans ovu), between hx0 hy1 (((oxm.trans omv).trans ovu).trans ouy), between hm0 hv1 omv, between hm0 hu1 (omv.trans ovu), between hm0 hy1 ((omv.trans ovu).trans ouy), between hv0 hu1 ovu, between hv0 hy1 (ovu.trans ouy), between hu0 hy1 ouy] at h
        clear hl
        unfold m at *
        first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
      · subst v
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hu1 (oxm.trans omu), between hx0 hy1 ((oxm.trans omu).trans ouy), between hm0 hu1 omu, between hm0 hy1 (omu.trans ouy), between hu0 hy1 ouy] at h
        clear hl
        unfold m at *
        first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
      · rcases lt_trichotomy v y with ovy | he | oyv
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hu1 (oxm.trans omu), between hx0 hv1 ((oxm.trans omu).trans ouv), between hx0 hy1 (((oxm.trans omu).trans ouv).trans ovy), between hm0 hu1 omu, between hm0 hv1 (omu.trans ouv), between hm0 hy1 ((omu.trans ouv).trans ovy), between hu0 hv1 ouv, between hu0 hy1 (ouv.trans ovy), between hv0 hy1 ovy] at h
          clear hl
          unfold m at *
          first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
        · subst v
          simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hu1 (oxm.trans omu), between hx0 hy1 ((oxm.trans omu).trans ouy), between hm0 hu1 omu, between hm0 hy1 (omu.trans ouy), between hu0 hy1 ouy] at h
          clear hl
          unfold m at *
          first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hu1 (oxm.trans omu), between hx0 hy1 ((oxm.trans omu).trans ouy), between hx0 hv1 (((oxm.trans omu).trans ouy).trans oyv), between hm0 hu1 omu, between hm0 hy1 (omu.trans ouy), between hm0 hv1 ((omu.trans ouy).trans oyv), between hu0 hy1 ouy, between hu0 hv1 (ouy.trans oyv), between hy0 hv1 oyv] at h
          clear hl
          unfold m at *
          first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith

lemma pair_5 {x y v : ℝ} (c : counter x y)
     (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (h : win [m,x,y,y,v] y ∧ win [m,x,y,y,v] v)
    (hl : ∀ z : ℝ, 0 ≤ z ∧ z ≤ 1 → ¬solo [m,x,y,y] z) : False := by
  obtain ⟨hx0,oxm,omy,hy1,hg⟩ := c
  have hm0 := ml
  have hm1 := mr
  have hx1 := oxm.le.trans hm1
  have hy0 := hm0.trans omy.le
  unfold good at hg
  rcases lt_trichotomy v x with ovx | he | oxv
  · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
    simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
      List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hv0 hx1 ovx, between hv0 hm1 (ovx.trans oxm), between hv0 hy1 ((ovx.trans oxm).trans omy), between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hm0 hy1 omy] at h
    let z : ℝ := (v+x)/2
    have hz0 : 0 ≤ z := by unfold z; linarith
    have hz1 : z ≤ 1 := by unfold z; linarith
    have ozx : z < x := by unfold z; unfold m at *; linarith
    apply hl z ⟨hz0,hz1⟩
    simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
    simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
      List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hz0 hx1 ozx, between hz0 hm1 (ozx.trans oxm), between hz0 hy1 ((ozx.trans oxm).trans omy), between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hm0 hy1 omy]
    unfold z
    unfold m at *
    repeat' apply And.intro
    all_goals linarith
  · subst v
    simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
    simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
      List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hm0 hy1 omy] at h
    let z : ℝ := 3*x/4
    have hz0 : 0 ≤ z := by unfold z; linarith
    have hz1 : z ≤ 1 := by unfold z; linarith
    have ozx : z < x := by unfold z; unfold m at *; linarith
    apply hl z ⟨hz0,hz1⟩
    simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
    simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
      List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hz0 hx1 ozx, between hz0 hm1 (ozx.trans oxm), between hz0 hy1 ((ozx.trans oxm).trans omy), between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hm0 hy1 omy]
    unfold z
    unfold m at *
    repeat' apply And.intro
    all_goals linarith
  · rcases lt_trichotomy v m with ovm | he | omv
    · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hv1 oxv, between hx0 hm1 (oxv.trans ovm), between hx0 hy1 ((oxv.trans ovm).trans omy), between hv0 hm1 ovm, between hv0 hy1 (ovm.trans omy), between hm0 hy1 omy] at h
      clear hl
      unfold m at *
      first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
    · subst v
      simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hm0 hy1 omy] at h
      clear hl
      unfold m at *
      first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
    · rcases lt_trichotomy v y with ovy | he | oyv
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hv1 (oxm.trans omv), between hx0 hy1 ((oxm.trans omv).trans ovy), between hm0 hv1 omv, between hm0 hy1 (omv.trans ovy), between hv0 hy1 ovy] at h
        clear hl
        unfold m at *
        first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
      · subst v
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hm0 hy1 omy] at h
        clear hl
        unfold m at *
        first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hx0 hv1 ((oxm.trans omy).trans oyv), between hm0 hy1 omy, between hm0 hv1 (omy.trans oyv), between hy0 hv1 oyv] at h
        clear hl
        unfold m at *
        first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith

lemma pair_6 {x y u v : ℝ} (c : counter x y)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (oyu : y < u) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (h : win [m,x,y,u,v] u ∧ win [m,x,y,u,v] v)
    (hl : ∀ z : ℝ, 0 ≤ z ∧ z ≤ 1 → ¬solo [m,x,y,u] z) : False := by
  obtain ⟨hx0,oxm,omy,hy1,hg⟩ := c
  have hm0 := ml
  have hm1 := mr
  have hx1 := oxm.le.trans hm1
  have hy0 := hm0.trans omy.le
  unfold good at hg
  rcases lt_trichotomy v x with ovx | he | oxv
  · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
    simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
      List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hv0 hx1 ovx, between hv0 hm1 (ovx.trans oxm), between hv0 hy1 ((ovx.trans oxm).trans omy), between hv0 hu1 (((ovx.trans oxm).trans omy).trans oyu), between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hx0 hu1 ((oxm.trans omy).trans oyu), between hm0 hy1 omy, between hm0 hu1 (omy.trans oyu), between hy0 hu1 oyu] at h
    let z : ℝ := (v+x)/2
    have hz0 : 0 ≤ z := by unfold z; linarith
    have hz1 : z ≤ 1 := by unfold z; linarith
    have ozx : z < x := by unfold z; unfold m at *; linarith
    apply hl z ⟨hz0,hz1⟩
    simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
    simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
      List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hz0 hx1 ozx, between hz0 hm1 (ozx.trans oxm), between hz0 hy1 ((ozx.trans oxm).trans omy), between hz0 hu1 (((ozx.trans oxm).trans omy).trans oyu), between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hx0 hu1 ((oxm.trans omy).trans oyu), between hm0 hy1 omy, between hm0 hu1 (omy.trans oyu), between hy0 hu1 oyu]
    unfold z
    unfold m at *
    repeat' apply And.intro
    all_goals linarith
  · subst v
    simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
    simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
      List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hx0 hu1 ((oxm.trans omy).trans oyu), between hm0 hy1 omy, between hm0 hu1 (omy.trans oyu), between hy0 hu1 oyu] at h
    let z : ℝ := 3*x/4
    have hz0 : 0 ≤ z := by unfold z; linarith
    have hz1 : z ≤ 1 := by unfold z; linarith
    have ozx : z < x := by unfold z; unfold m at *; linarith
    apply hl z ⟨hz0,hz1⟩
    simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
    simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
      List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hz0 hx1 ozx, between hz0 hm1 (ozx.trans oxm), between hz0 hy1 ((ozx.trans oxm).trans omy), between hz0 hu1 (((ozx.trans oxm).trans omy).trans oyu), between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hx0 hu1 ((oxm.trans omy).trans oyu), between hm0 hy1 omy, between hm0 hu1 (omy.trans oyu), between hy0 hu1 oyu]
    unfold z
    unfold m at *
    repeat' apply And.intro
    all_goals linarith
  · rcases lt_trichotomy v m with ovm | he | omv
    · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hv1 oxv, between hx0 hm1 (oxv.trans ovm), between hx0 hy1 ((oxv.trans ovm).trans omy), between hx0 hu1 (((oxv.trans ovm).trans omy).trans oyu), between hv0 hm1 ovm, between hv0 hy1 (ovm.trans omy), between hv0 hu1 ((ovm.trans omy).trans oyu), between hm0 hy1 omy, between hm0 hu1 (omy.trans oyu), between hy0 hu1 oyu] at h
      clear hl
      unfold m at *
      first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
    · subst v
      simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hx0 hu1 ((oxm.trans omy).trans oyu), between hm0 hy1 omy, between hm0 hu1 (omy.trans oyu), between hy0 hu1 oyu] at h
      clear hl
      unfold m at *
      first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
    · rcases lt_trichotomy v y with ovy | he | oyv
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hv1 (oxm.trans omv), between hx0 hy1 ((oxm.trans omv).trans ovy), between hx0 hu1 (((oxm.trans omv).trans ovy).trans oyu), between hm0 hv1 omv, between hm0 hy1 (omv.trans ovy), between hm0 hu1 ((omv.trans ovy).trans oyu), between hv0 hy1 ovy, between hv0 hu1 (ovy.trans oyu), between hy0 hu1 oyu] at h
        clear hl
        unfold m at *
        first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
      · subst v
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hx0 hu1 ((oxm.trans omy).trans oyu), between hm0 hy1 omy, between hm0 hu1 (omy.trans oyu), between hy0 hu1 oyu] at h
        clear hl
        unfold m at *
        first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
      · rcases lt_trichotomy v u with ovu | he | ouv
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hx0 hv1 ((oxm.trans omy).trans oyv), between hx0 hu1 (((oxm.trans omy).trans oyv).trans ovu), between hm0 hy1 omy, between hm0 hv1 (omy.trans oyv), between hm0 hu1 ((omy.trans oyv).trans ovu), between hy0 hv1 oyv, between hy0 hu1 (oyv.trans ovu), between hv0 hu1 ovu] at h
          clear hl
          unfold m at *
          first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
        · subst v
          simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hx0 hu1 ((oxm.trans omy).trans oyu), between hm0 hy1 omy, between hm0 hu1 (omy.trans oyu), between hy0 hu1 oyu] at h
          clear hl
          unfold m at *
          first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm, between hx0 hy1 (oxm.trans omy), between hx0 hu1 ((oxm.trans omy).trans oyu), between hx0 hv1 (((oxm.trans omy).trans oyu).trans ouv), between hm0 hy1 omy, between hm0 hu1 (omy.trans oyu), between hm0 hv1 ((omy.trans oyu).trans ouv), between hy0 hu1 oyu, between hy0 hv1 (oyu.trans ouv), between hu0 hv1 ouv] at h
          clear hl
          unfold m at *
          first | linarith | rcases hg with h1|h1|h1|h1 <;> linarith

lemma no_pair {x y u v : ℝ} (c : counter x y)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (h : win [m,x,y,u,v] u ∧ win [m,x,y,u,v] v)
    (hl : ∀ z : ℝ, 0 ≤ z ∧ z ≤ 1 → ¬solo [m,x,y,u] z) : False := by
  rcases lt_trichotomy u x with a|a|a
  · exact pair_0 c hu.1 hu.2 a hv.1 hv.2 h hl
  · subst u; exact pair_1 c hv.1 hv.2 h hl
  rcases lt_trichotomy u m with b|b|b
  · exact pair_2 c hu.1 hu.2 a b hv.1 hv.2 h hl
  · subst u; exact pair_3 c hv.1 hv.2 h hl
  rcases lt_trichotomy u y with d|d|d
  · exact pair_4 c hu.1 hu.2 b d hv.1 hv.2 h hl
  · subst u; exact pair_5 c hv.1 hv.2 h hl
  exact pair_6 c hu.1 hu.2 d hv.1 hv.2 h hl

lemma empty {x y : ℝ} {k : ℕ} {ys : List ℝ} (c : counter x y)
    (r : Rest [m,x,y] k ys) (k2 : k ≤ 2) : ys = [] := by
  have l := r.size
  match ys with
  | [] => rfl
  | [u] => exact (no_single c (r.bounds u (by simp)) (r.wins u (by simp))).elim
  | [u,v] =>
    simp at l
    have g : win [m,x,y,u,v] u := r.wins u (by simp)
    have h : win [m,x,y,u,v] v := r.wins v (by simp)
    exfalso
    apply no_pair c (r.bounds u (by simp)) (r.bounds v (by simp)) ⟨g,h⟩
    intro z hz soloZ
    rcases r.last (by omega) with ⟨a,_⟩|⟨ps,t,e,b⟩
    · simp at a; omega
    have he := List.append_inj' (show [u] ++ [v] = ps ++ [t] from e) rfl
    obtain ⟨rfl,et⟩ := he
    have et' : v = t := by simpa using et
    subst t
    have tt : value [m,x,y,u,v] v < 1 := val_pair (xs := [m,x,y]) g h
    exact (not_le.mpr tt) ((val_solo soloZ).symm.le.trans (b z hz))
  | _ :: _ :: _ :: _ => simp at l; omega

end
end UEl

namespace UEl
lemma safe_value {x y : ℝ} {ys : List ℝ} {k : ℕ} (c : counter x y ∨ counter y x)
    (r : Rest [m,x,y] k ys) (k2 : k ≤ 2) : ys = [] := by
  rcases c with c|c
  · exact empty c r k2
  · exact empty c (rest_perm (List.Perm.cons m (List.Perm.swap y x [])) r) k2

end UEl

theorem uniform_electoral_five_opposite_reply_deterrence {x y : ℝ} {ys : List ℝ} {k : ℕ}
    (c : UEl.counter x y ∨ UEl.counter y x)
    (r : UEl.Rest [1/2,x,y] k ys) (k2 : k ≤ 2) : ys = [] := UEl.safe_value c r k2
