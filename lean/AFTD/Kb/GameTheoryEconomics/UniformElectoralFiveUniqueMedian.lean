import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsUniformElectoralSpe
import AFTD.Kb.GameTheoryEconomics.SequentialElectoralPlay
import AFTD.Kb.GameTheoryEconomics.UniformElectoralFiveOppositeReply
import AFTD.Kb.GameTheoryEconomics.UniformElectoralFiveInteriorReply
import AFTD.Kb.GameTheoryEconomics.UniformElectoralFiveOppositeReplyDeterrence
import AFTD.Kb.GameTheoryEconomics.UniformElectoralPayoff
import AFTD.Kb.GameTheoryEconomics.IsValidCandidateAction
import AFTD.Kb.GameTheoryEconomics.UniformElectoralFiveForcedMedianContinuation
import AFTD.Kb.GameTheoryEconomics.UniformElectoralShare
import AFTD.Kb.GameTheoryEconomics.UniformElectoralFiveMedianExists
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# uniform_electoral_five_unique_median

Topic: equilibria   Node: 273a58dd2b8a

Provenance: original. Related work: arXiv:2612.23214, Section 4.5, Remark 3. Proposition 5 excludes median play for one nonuniform distribution. The question concerns the uniform distribution on [0,1], retaining all ties.

The following two claims hold together for the five-player uniform election. First, there exists a pure profile σ of type List (Option ℝ) → Option ℝ satisfying is_uniform_electoral_spe 5 σ and sequential_electoral_play σ 5 [] = [some (1/2), none, none, none, some (1/2)]. Second, every pure profile σ of the same type with is_uniform_electoral_spe 5 σ satisfies this same equality. The outcome is unique, with no uniqueness requirement on strategies.
-/

namespace UEl
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2400000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
lemma force_quarters {x : ℝ} (hx : 0 < x) (sm : 4*x ≤ 1) :
    ∃ z, choice z ∧ ∀ ys, Rest [x,1-x,z] 1 ys → 0 < value ([x,1-x,z] ++ ys) z := by
  let y := 1-x
  let z := (1:ℝ)/2-x
  let t := (1:ℝ)/2+x
  have ey : y = 1-x := rfl
  have ez : z = (1:ℝ)/2-x := rfl
  have et : t = (1:ℝ)/2+x := rfl
  have hx0 := hx.le
  have hx1 : x ≤ 1 := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hy1 : y ≤ 1 := by linarith
  have hz0 : 0 ≤ z := by linarith
  have hz1 : z ≤ 1 := by linarith
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t ≤ 1 := by linarith
  have score4 :
      sh [x,y,z,t] x = 1/4 ∧ sh [x,y,z,t] y = 1/4 ∧
      sh [x,y,z,t] z = 1/4 ∧ sh [x,y,z,t] t = 1/4 := by
    rcases sm.eq_or_lt with h|h
    · have a : x = 1/4 := by linarith
      norm_num [y,z,t,a,sh,uniform_electoral_share,List.count_cons,min_def,max_def]
    have oxz : x < z := by linarith
    have ozt : z < t := by linarith
    have oty : t < y := by linarith
    simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
      List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hz1 oxz, between hx0 ht1 (oxz.trans ozt), between hx0 hy1 ((oxz.trans ozt).trans oty), between hz0 ht1 ozt, between hz0 hy1 (ozt.trans oty), between ht0 hy1 oty]
    repeat' apply And.intro
    all_goals linarith
  obtain ⟨a,b,c,d⟩ := score4
  have each : 0 < value [x,y,z,t] t ∧ 0 < value [x,y,z,t] z := by
    norm_num [value,a,b,c,d]
  have only (u : ℝ) (hu : choice u) (h : win [x,y,z,u] u) : u = t := by
    obtain ⟨hu0,hu1⟩ := hu
    rcases sm.eq_or_lt with e|e
    · have oxz : z = x := by linarith
      have oxy : x < y := by linarith
      rw [oxz] at h
      rcases lt_trichotomy u x with oux | he | oxu
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hy1 (oux.trans oxy), between hx0 hy1 oxy] at h
        linarith
      · subst u
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy] at h
        linarith
      · rcases lt_trichotomy u y with ouy | he | oyu
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hu1 oxu, between hx0 hy1 (oxu.trans ouy), between hu0 hy1 ouy] at h
          linarith
        · subst u
          simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy] at h
          linarith
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hy1 oxy, between hx0 hu1 (oxy.trans oyu), between hy0 hu1 oyu] at h
          linarith
    have oxz : x < z := by linarith
    have ozy : z < y := by linarith
    rcases lt_trichotomy u x with oux | he | oxu
    · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hu0 hx1 oux, between hu0 hz1 (oux.trans oxz), between hu0 hy1 ((oux.trans oxz).trans ozy), between hx0 hz1 oxz, between hx0 hy1 (oxz.trans ozy), between hz0 hy1 ozy] at h
      linarith
    · subst u
      simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
      simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
        List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hz1 oxz, between hx0 hy1 (oxz.trans ozy), between hz0 hy1 ozy] at h
      linarith
    · rcases lt_trichotomy u z with ouz | he | ozu
      · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hu1 oxu, between hx0 hz1 (oxu.trans ouz), between hx0 hy1 ((oxu.trans ouz).trans ozy), between hu0 hz1 ouz, between hu0 hy1 (ouz.trans ozy), between hz0 hy1 ozy] at h
        linarith
      · subst u
        simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
        simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
          List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
          Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hz1 oxz, between hx0 hy1 (oxz.trans ozy), between hz0 hy1 ozy] at h
        linarith
      · rcases lt_trichotomy u y with ouy | he | oyu
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hz1 oxz, between hx0 hu1 (oxz.trans ozu), between hx0 hy1 ((oxz.trans ozu).trans ouy), between hz0 hu1 ozu, between hz0 hy1 (ozu.trans ouy), between hu0 hy1 ouy] at h
          linarith
        · subst u
          simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hz1 oxz, between hx0 hy1 (oxz.trans ozy), between hz0 hy1 ozy] at h
          linarith
        · simp only [win, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append] at h
          simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
            List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
            Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hz1 oxz, between hx0 hy1 (oxz.trans ozy), between hx0 hu1 ((oxz.trans ozy).trans oyu), between hz0 hy1 ozy, between hz0 hu1 (ozy.trans oyu), between hy0 hu1 oyu] at h
          linarith
  refine ⟨z,⟨hz0,hz1⟩,?_⟩
  intro ys r
  change Rest [x,y,z] 1 ys at r
  change 0 < value ([x,y,z] ++ ys) z
  have sz := r.size
  match ys with
  | [] =>
    rcases r.last (by decide) with ⟨_,a⟩|⟨_,_,e,_⟩
    · exact ((not_le.mpr each.1) (a t ⟨ht0,ht1⟩)).elim
    · simp at e
  | [u] =>
    have e := only u (r.bounds u (by simp)) (r.wins u (by simp))
    rw [e]
    exact each.2
  | _ :: _ :: _ => simp at sz

lemma quarto {σ : List (Option ℝ) → Option ℝ} (hs : is_uniform_electoral_spe 5 σ)
    {h : List (Option ℝ)} (vh : valid h) (len : h.length+2=5)
    {x : ℝ} (hx : 0 < x) (sm : 4*x ≤ 1) (loc : positions h = [x,1-x])
    (o : positions (sequential_electoral_play σ 2 h) = [x,1-x]) : False := by
  obtain ⟨a,ha⟩ := hs h (by omega) vh
  have cut : σ h = none := by
    obtain ⟨ys,e,_⟩ := play_rest hs 1 _ (playable vh a) (by simp;omega)
    change positions (sequential_electoral_play σ 1 (h ++ [σ h])) = _ at o
    rw [e,pos_add,loc] at o
    cases q : σ h with
    | none => rfl
    | some v =>
      rw [q] at o
      have n := congrArg List.length o
      simp at n
  obtain ⟨z,hz,w⟩ := force_quarters hx sm
  obtain ⟨ys,e,r⟩ := rest_after hs vh (t:=1) len hz
  rw [loc] at e r
  have t := ha (some z) hz
  rw [cut,show 5-(h.length+1)=1 by omega,payoff_eq,e] at t
  exact (not_le.mpr (w ys r)) t

lemma no_wait {σ : List (Option ℝ) → Option ℝ} (hs : is_uniform_electoral_spe 5 σ)
    {h : List (Option ℝ)} {k : ℕ} (vh : valid h) (len : h.length+k=5) (k2 : 2 ≤ k)
    {x : ℝ} (hx : 0 < x) (sm : 4*x ≤ 1) (loc : positions h = [x,1-x])
    (o : positions (sequential_electoral_play σ k h) = [x,1-x]) : False := by
  induction k generalizing h with
  | zero => omega
  | succ k ih =>
    by_cases he : k=1
    · subst k
      exact quarto hs vh len hx sm loc o
    have a := (hs h (by omega) vh).1
    obtain ⟨ys,e,_⟩ := play_rest hs k _ (playable vh a) (by simp;omega)
    change positions (sequential_electoral_play σ k (h ++ [σ h])) = _ at o
    have p : positions (h ++ [σ h]) = [x,1-x] := by
      rw [e,pos_add,loc] at o
      rw [pos_add,loc]
      cases hv : σ h with
      | none => simp
      | some v =>
        rw [hv] at o
        have n := congrArg List.length o
        simp at n
    exact ih (playable vh a) (by simp;omega) (by omega) p o

lemma pair_relation {x y : ℝ} (vx : choice x) (vy : choice y) (lt : x < m)
    (a : win [x,y] x) (b : win [x,y] y) : y=x ∨ y=1-x := by
  obtain ⟨hx0,hx1⟩ := vx
  obtain ⟨hy0,hy1⟩ := vy
  have e := le_antisymm (b x (by simp)) (a y (by simp))
  rcases lt_trichotomy x y with oxy|he|oyx
  · right
    simp (disch := assumption) only [sh,uniform_electoral_share,List.foldr_cons,
      List.foldr_nil,List.count_cons,List.count_nil,beq_iff_eq,mi1,ma0,mi,ma,
      lt_self_iff_false,if_true,if_false,Nat.cast_add,Nat.cast_zero,Nat.cast_one,
      add_zero,zero_add,div_one,sub_zero,ltinfo oxy] at e
    linarith
  · exact .inl he.symm
  · right
    simp (disch := assumption) only [sh,uniform_electoral_share,List.foldr_cons,
      List.foldr_nil,List.count_cons,List.count_nil,beq_iff_eq,mi1,ma0,mi,ma,
      lt_self_iff_false,if_true,if_false,Nat.cast_add,Nat.cast_zero,Nat.cast_one,
      add_zero,zero_add,div_one,sub_zero,ltinfo oyx] at e
    linarith

lemma last_mid {x : ℝ} (hx0 : 0 ≤ x) (oxm : x < m) :
    solo [x] m ∧ solo [x,x] m := by
  have hm0 := ml
  have hm1 := mr
  have hx1 := oxm.le.trans hm1
  constructor
  · simp only [solo,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,
      List.nil_append,List.cons_append]
    simp (disch := assumption) only [sh,uniform_electoral_share,List.foldr_cons,
      List.foldr_nil,List.count_cons,List.count_nil,beq_iff_eq,mi1,ma0,mi,ma,
      lt_self_iff_false,if_true,if_false,Nat.cast_add,Nat.cast_zero,Nat.cast_one,
      add_zero,zero_add,div_one,sub_zero,ltinfo oxm]
    unfold m at *
    linarith
  · simp only [solo, List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,true_and,List.nil_append,List.cons_append]
    simp only [sh5,sh4,sh3,low_self,up_self,min_self,max_self,
      List.count_cons,List.count_nil,beq_iff_eq,if_true,if_false,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,add_zero,zero_add,div_one,sub_zero,and_true,true_and,le_refl, between hx0 hm1 oxm]
    unfold m at *
    constructor <;> linarith

lemma tight {x : ℝ} {ys : List ℝ} (vx : choice x) (r : Rest [x] 4 ys) (high : 1/2 ≤ value (x::ys) x) :
    ∃ y, ys = [y] ∧ choice y ∧ win [x,y] x ∧ win [x,y] y ∧ value [x,y] y < 1 := by
  have h := val_win (show 0 ≤ value (x::ys) x by linarith)
  cases ys with
  | nil =>
    rcases r.last (by decide) with ⟨_,w⟩|⟨ps,v,e,_⟩
    · have u := w x vx
      change value [x,x] x ≤ 0 at u
      norm_num [value] at u
    · simp at e
  | cons y zs =>
    have g : win (x::y::zs) y := r.wins _ (by simp)
    cases zs with
    | nil =>
      refine ⟨y,rfl,r.bounds _ (by simp),h,g,?_⟩
      exact val_pair (xs:=[]) h g
    | cons z ts =>
      have f : win (x::y::z::ts) z := r.wins _ (by simp)
      have e1 := le_antisymm (h y (by simp)) (g x (by simp))
      have e2 := le_antisymm (h z (by simp)) (f x (by simp))
      rw [val_of_win h] at high
      simp only [List.map_cons,e1,e2,List.count_cons_self] at high
      exfalso
      apply (not_lt.mpr high)
      apply one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 2)
      norm_cast
      omega

lemma not_left {σ : List (Option ℝ) → Option ℝ} (hs : is_uniform_electoral_spe 5 σ)
    {x : ℝ} (vx : choice x) (oxm : x < m) (a : σ [] = some x)
    (high : 1/2 ≤ uniform_electoral_payoff (σ []) (sequential_electoral_play σ 5 [])) : False := by
  change 1/2 ≤ uniform_electoral_payoff (σ []) (sequential_electoral_play σ 4 [σ []]) at high
  rw [a,payoff_eq] at high
  have h0 : valid [some x] := by simpa [valid] using (show is_valid_candidate_action (some x) from vx)
  obtain ⟨ys,o,r⟩ := play_rest hs 4 [some x] h0 rfl
  rw [o] at high
  change Rest [x] 4 ys at r
  obtain ⟨y,ey,vy,wx,wy,loss⟩ := tight vx r high
  subst ys
  obtain ⟨q,t,vq,lq,tb,pq,aq,eq⟩ := findlast hs [some x] 4 h0 rfl [] y o
  have limit : t ≤ 3 := by simp at tb;omega
  change positions q = [x] at pq
  have tooLow : ¬ 1 ≤ value (positions q ++ [y]) y := by rw [pq];exact not_le.mpr loss
  have lm := last_mid vx.1 oxm
  have pos : 0 < t := by
    by_contra! h
    apply tooLow
    apply secure hs vq lq aq eq (z:=m) ⟨ml,mr⟩ (by rw [pq];exact lm.1)
    intro ys d
    exact List.eq_nil_of_length_eq_zero (by have := d.size;omega)
  let hist := q ++ [some y]
  have vh : valid hist := playable vq vy
  have lh : hist.length+t = 5 := by simp [hist];omega
  have ph : positions hist = [x,y] := by unfold hist;rw [pos_add,pq];rfl
  have orig := eq
  change positions (sequential_electoral_play σ t (q ++ [σ q])) = _ at eq
  rw [aq,pq] at eq
  have fin : positions (sequential_electoral_play σ t hist) = [x,y] := eq
  have no : ¬ solo [x,y] m := by
    intro sm
    obtain ⟨zs,e,d⟩ := play_rest hs t hist vh lh
    rw [ph,fin] at e
    rw [ph] at d
    have ne : zs = [] := List.append_cancel_left (show [x,y] ++ zs = [x,y] ++ [] by
      rw [List.append_nil];exact e.symm)
    subst zs
    rcases d.last pos with ⟨_,b⟩|⟨ps,u,f,_⟩
    · exact (not_le.mpr (show (0:ℝ) < 1 by norm_num)) ((val_solo sm).ge.trans (b m ⟨ml,mr⟩))
    · simp at f
  have sy : y = 1-x := by
    rcases pair_relation vx vy oxm wx wy with h|h
    · rw [h] at no
      exact (no lm.2).elim
    exact h
  have xp : 0 < x := by
    rcases vx.1.eq_or_lt with h|h
    · apply False.elim
      apply no
      rw [sy,← h]
      norm_num [solo,m,sh,uniform_electoral_share,List.count_cons,min_def,max_def]
    exact h
  let b := (2-x)/3
  have cr : across x b := ⟨xp,oxm,by unfold b;ring⟩
  have shb := across_safe cr
  by_cases sm : 4*x ≤ 1
  · by_cases two : 2 ≤ t
    · rw [sy] at ph fin
      exact no_wait hs vh lh two xp sm ph fin
    · apply tooLow
      refine secure hs vq lq aq orig shb.1 (by rw [pq];exact shb.2.1) ?_
      intro ys d
      rw [pq] at d
      exact shielded shb (by omega) d
  · apply tooLow
    have lo : positions (q ++ [some b]) = [x,b] := by rw [pos_add,pq];rfl
    have e := uniform_electoral_five_interior_reply hs (playable vq (a:=some b) shb.1) (k:=t) (by simp;omega)
      limit lo (by linarith) oxm (by unfold b;ring)
    change positions (sequential_electoral_play σ t (q ++ [some b])) = [x,b] at e
    have best := best_against hs vq lq aq orig b shb.1
    rw [e] at best
    exact (val_solo shb.2.1).ge.trans best

def reflect (x : ℝ) : ℝ := 1-x
def turn (a : Option ℝ) := a.map reflect
def mirror (h : List (Option ℝ)) := h.map turn
def reverseProfile (σ : List (Option ℝ) → Option ℝ) :=
  fun h => turn (σ (mirror h))

lemma reflect_share (xs : List ℝ) (x : ℝ) :
    sh (xs.map reflect) (reflect x) = sh xs x := by
  let L := fun (a : ℝ) (s : List ℝ) =>
    s.foldr (fun y t => if y < a then max ((a+y)/2) t else t) 0
  let R := fun (a : ℝ) (s : List ℝ) =>
    s.foldr (fun y t => if a < y then min ((a+y)/2) t else t) 1
  have eq (s : List ℝ) : L (reflect x) (s.map reflect) = 1-R x s ∧
      R (reflect x) (s.map reflect) = 1-L x s := by
    induction s with
    | nil => simp [L,R]
    | cons a s ih =>
      obtain ⟨l,r⟩ := ih
      unfold L R at *
      simp only [List.map_cons,List.foldr_cons,l,r]
      constructor
      · by_cases h : x < a
        · rw [if_pos (show reflect a < reflect x by unfold reflect;linarith),if_pos h]
          rw [max_def,min_def]
          unfold reflect
          split_ifs <;> linarith
        · rw [if_neg (show ¬reflect a < reflect x by unfold reflect;linarith),if_neg h]
      · by_cases h : a < x
        · rw [if_pos (show reflect x < reflect a by unfold reflect;linarith),if_pos h]
          rw [max_def,min_def]
          unfold reflect
          split_ifs <;> linarith
        · rw [if_neg (show ¬reflect x < reflect a by unfold reflect;linarith),if_neg h]
  have inj : Function.Injective reflect := by
    intro u v h
    unfold reflect at h
    linarith
  change (R (reflect x) (xs.map reflect) - L (reflect x) (xs.map reflect)) /
      ((xs.map reflect).count (reflect x) : ℝ) = (R x xs - L x xs) / (xs.count x : ℝ)
  rw [(eq xs).1,(eq xs).2,List.count_map_of_injective _ _ inj]
  ring

lemma turn_turn (a : Option ℝ) : turn (turn a) = a := by
  cases a <;> simp [turn,reflect]
lemma turn_valid {a : Option ℝ} (h : is_valid_candidate_action a) :
    is_valid_candidate_action (turn a) := by
  cases a with
  | none => trivial
  | some x =>
    change 0 ≤ x ∧ x ≤ 1 at h
    change 0 ≤ 1-x ∧ 1-x ≤ 1
    constructor <;> linarith

lemma mirrored_pay (a : Option ℝ) (h : List (Option ℝ)) :
    uniform_electoral_payoff (turn a) (mirror h) = uniform_electoral_payoff a h := by
  have eq : positions (mirror h) = (positions h).map reflect := by
    induction h with
    | nil => rfl
    | cons b h ih =>
      cases b <;> simp [positions,mirror,turn,List.filterMap_cons] at *
      all_goals exact ih
  rw [payoff_eq,payoff_eq,eq]
  cases a with
  | none => rfl
  | some x =>
    change value ((positions h).map reflect) (reflect x) = value (positions h) x
    unfold value
    simp only [List.all_map,List.map_map,Function.comp_def,reflect_share]

lemma rev_play (σ : List (Option ℝ) → Option ℝ) (k : ℕ) (h : List (Option ℝ)) :
    mirror (sequential_electoral_play (reverseProfile σ) k h) =
      sequential_electoral_play σ k (mirror h) := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    change mirror (sequential_electoral_play (reverseProfile σ) k
      (h ++ [reverseProfile σ h])) = sequential_electoral_play σ k (mirror h ++ [σ (mirror h)])
    rw [ih]
    have eq : mirror (h ++ [reverseProfile σ h]) = mirror h ++ [σ (mirror h)] := by
      simp only [mirror,List.map_append,List.map_cons,List.map_nil,reverseProfile,turn_turn]
    rw [eq]

lemma rev_spe {σ : List (Option ℝ) → Option ℝ} (hs : is_uniform_electoral_spe 5 σ) :
    is_uniform_electoral_spe 5 (reverseProfile σ) := by
  intro h len hv
  have hl : (mirror h).length = h.length := List.length_map turn
  have vv : valid (mirror h) := by
    intro a ha
    obtain ⟨t,ht,e⟩ := List.mem_map.mp ha
    rw [← e]
    exact turn_valid (hv _ ht)
  obtain ⟨a,b⟩ := hs (mirror h) (by omega) vv
  refine ⟨turn_valid a,fun t ht => ?_⟩
  have e (v : Option ℝ) : mirror (h ++ [v]) = mirror h ++ [turn v] := by simp [mirror]
  have q : turn (reverseProfile σ h) = σ (mirror h) := turn_turn _
  rw [← mirrored_pay t,← mirrored_pay (reverseProfile σ h),rev_play,rev_play,e,e,q,← hl]
  exact b (turn t) (turn_valid ht)

lemma nonleft {σ : List (Option ℝ) → Option ℝ} (hs : is_uniform_electoral_spe 5 σ)
    {x : ℝ} (a : σ [] = some x) : m ≤ x := by
  obtain ⟨va,op⟩ := hs [] (by decide) (by simp)
  have e := op (some m) ⟨ml,mr⟩
  change uniform_electoral_payoff (some m) (sequential_electoral_play σ 4 [some m]) ≤
    uniform_electoral_payoff (σ []) (sequential_electoral_play σ 5 []) at e
  rw [forced hs] at e
  rw [a] at va
  by_contra! lt
  apply not_left hs va lt a
  apply le_trans _ e
  norm_num [uniform_electoral_payoff,List.filterMap_cons]

lemma unique_open {σ : List (Option ℝ) → Option ℝ} (hs : is_uniform_electoral_spe 5 σ) :
    σ [] = some m := by
  cases a : σ [] with
  | none =>
    have e := (hs [] (by decide) (by simp)).2 (some m) ⟨ml,mr⟩
    change uniform_electoral_payoff (some m) (sequential_electoral_play σ 4 [some m]) ≤
      uniform_electoral_payoff (σ []) (sequential_electoral_play σ 5 []) at e
    rw [a,forced hs] at e
    norm_num [uniform_electoral_payoff,List.filterMap_cons] at e
  | some x =>
    have b : reverseProfile σ [] = some (1-x) := by
      change turn (σ []) = _
      rw [a]
      rfl
    have l := nonleft hs a
    have r := nonleft (rev_spe hs) b
    unfold m at *
    congr 1
    linarith

end
end UEl

theorem uniform_electoral_five_unique_median :
    (∃ σ : List (Option ℝ) → Option ℝ, is_uniform_electoral_spe 5 σ ∧
      sequential_electoral_play σ 5 [] = [some (1/2), none, none, none, some (1/2)]) ∧
    (∀ σ : List (Option ℝ) → Option ℝ, is_uniform_electoral_spe 5 σ →
      sequential_electoral_play σ 5 [] = [some (1/2), none, none, none, some (1/2)]) := by
  refine ⟨uniform_electoral_five_median_exists,?_⟩
  intro σ hs
  change sequential_electoral_play σ 4 [σ []] = _
  rw [UEl.unique_open hs]
  exact uniform_electoral_five_forced_median_continuation hs
