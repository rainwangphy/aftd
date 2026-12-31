import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstBandStops
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstThresholdObstruction
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstPeakBound
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaGainOrderIff
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mixed_manna_first_lower_band

Topic: fair_division   Node: fff0300ea90a

Provenance: helper lemma. OP-13, IN-3693. Obstruction to choosing a first test from the lower levels in mixed_manna_first_gain. Extends the six-witness calculation by including the gains and unavoidable losses from a sequence of redistributions of parked goods. See 96790, 96793, 96811, 96822, 96824 and 96829.

There are three additive real agents and 38 items with weakly common signs and no simultaneous nonnegative assignment. A nonempty family of efficient assignments failing EF1 has a first threshold, yet for every agent and every real threshold in (−253,−99] some move from the family gains it and some family member necessarily loses it on every move. A move goes to an efficient assignment strictly improving the source of a failed EF1 comparison and weakly preserving the third agent. Each agent is the source of a failure with utility −204 at some member. The minimum at members with a failure targeting another agent is −253 for each agent. For each cyclic triple i,j,k a family member with a failure from i to j meets every floor and strictly beats the j floor. Improving i and preserving k forces j to or below its floor. Each agent attains its individual maximum in an efficient allocation meeting all floors.
-/

namespace CoverExample
open Finset MixedManna MannaGain MannaFirst MannaSplit
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
private def demoAgent : Equiv.Perm (Fin 3) where
  toFun := ![1,2,0]
  invFun := ![2,0,1]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

private lemma ag0 : demoAgent 0 = 1 := rfl
private lemma ag1 : demoAgent 1 = 2 := rfl
private lemma ag2 : demoAgent 2 = 0 := rfl

private def demoItem : Equiv.Perm (Fin 38) where
  toFun := ![6,7,8,9,10,11,12,13,14,15,16,17,0,1,2,3,4,5,18,25,26,27,28,29,30,31,32,33,34,35,36,19,20,21,22,23,24,37]
  invFun := ![12,13,14,15,16,17,0,1,2,3,4,5,6,7,8,9,10,11,18,31,32,33,34,35,36,19,20,21,22,23,24,25,26,27,28,29,30,37]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

private def demoTurn (A : Assignment 38) : Assignment 38 :=
  fun t => demoAgent (A (demoItem.symm t))

private lemma demoTurn_at (A : Assignment 38) (t : Fin 38) :
    demoTurn A (demoItem t) = demoAgent (A t) := by
  simp only [demoTurn,Equiv.symm_apply_apply]

private lemma demoTurn_onto (B : Assignment 38) : ∃ A, demoTurn A = B := by
  refine ⟨fun t => demoAgent.symm (B (demoItem t)),?_⟩
  funext t
  simp only [demoTurn,Equiv.apply_symm_apply]

private lemma demoTurn_row (i : Fin 3) (t : Fin 38) :
    v (demoAgent i) (demoItem t) = v i t := by
  have h : ∀ r g, table (demoAgent r) (demoItem g) = table r g := by decide +kernel
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i t)

private lemma demoTurn_value (A : Assignment 38) (i j : Fin 3) :
    value v (demoTurn A) (demoAgent i) (demoAgent j) = value v A i j := by
  simp only [value,allocation_bundle,sum_filter]
  rw [← Equiv.sum_comp demoItem
    (fun t => if demoTurn A t = demoAgent j then v (demoAgent i) t else 0)]
  apply sum_congr rfl
  intro t _
  simp only [demoTurn_at,Equiv.apply_eq_iff_eq,demoTurn_row]

private lemma demoTurn_util (A : Assignment 38) (i : Fin 3) :
    Utility v (demoTurn A) (demoAgent i) = Utility v A i :=
  demoTurn_value A i i

private lemma demoTurn_fail {A : Assignment 38} {i j : Fin 3} (f : fails v A i j) :
    fails v (demoTurn A) (demoAgent i) (demoAgent j) := by
  constructor
  · rw [demoTurn_value,demoTurn_value]
    exact f.1
  intro t h
  obtain ⟨x,rfl⟩ := demoItem.surjective t
  have old : x ∈ allocation_bundle A i ∪ allocation_bundle A j := by
    simpa only [mem_union,allocation_bundle,mem_filter,mem_univ,true_and,
      demoTurn_at,Equiv.apply_eq_iff_eq] using h
  have e := f.2 x old
  rw [erase_value,erase_value] at e
  rw [erase_value,erase_value]
  simpa only [demoTurn_value,demoTurn_at,Equiv.apply_eq_iff_eq,demoTurn_row] using e

private lemma demoTurn_eff {A : Assignment 38} (p : efficient v A) :
    efficient v (demoTurn A) := by
  rintro ⟨B,q,r,h⟩
  obtain ⟨C,rfl⟩ := demoTurn_onto B
  obtain ⟨i,rfl⟩ := demoAgent.surjective r
  rw [demoTurn_value,demoTurn_value] at h
  refine p ⟨C,fun j => ?_,i,h⟩
  simpa only [demoTurn_value] using q (demoAgent j)

private lemma demoTurn_floors {A : Assignment 38} (a : ∀ r, L r ≤ Utility v A r) :
    ∀ r, L r ≤ Utility v (demoTurn A) r := by
  intro r
  obtain ⟨i,rfl⟩ := demoAgent.surjective r
  rw [demoTurn_util]
  exact a i

private lemma demoTurn_bad {A : Assignment 38} {i j : Fin 3}
    (p : efficient v A) (f : fails v A i j) : bad v (demoTurn A) := by
  refine ⟨demoTurn_eff p,fun h => ?_⟩
  have g := demoTurn_fail f
  rcases h (demoAgent i) (demoAgent j) with q|⟨x,hx,q⟩
  · exact g.1.not_ge q
  exact (g.2 x hx).not_ge q

private lemma demoTurn_high {i : Fin 3} (h : high v L i) : high v L (demoAgent i) := by
  obtain ⟨A,e,l,p⟩ := h
  refine ⟨demoTurn A,demoTurn_eff e,demoTurn_floors l,?_⟩
  intro B
  obtain ⟨C,rfl⟩ := demoTurn_onto B
  rw [demoTurn_util,demoTurn_util]
  exact p C

def Protected (A : Assignment 38) : Prop :=
  ∃ B, move v A B ∧ ∀ r, -98 ≤ Utility v A r → -98 ≤ Utility v B r

private lemma turnSafe {A : Assignment 38} (h : Protected A) :
    Protected (demoTurn A) := by
  obtain ⟨B,⟨p,i,j,f,g,w⟩,r⟩ := h
  refine ⟨demoTurn B,⟨demoTurn_eff p,demoAgent i,demoAgent j,demoTurn_fail f,?_,?_⟩,?_⟩
  · rwa [demoTurn_util,demoTurn_util]
  · intro a
    obtain ⟨u,rfl⟩ := demoAgent.surjective a
    rw [demoTurn_util,demoTurn_util]
    exact fun n m => w u (fun e => n (congrArg _ e)) (fun e => m (congrArg _ e))
  intro a
  obtain ⟨u,rfl⟩ := demoAgent.surjective a
  rw [demoTurn_util,demoTurn_util]
  exact r u


lemma safeX (n : Fin 14) : Protected (X n) := by
  obtain ⟨B,m,_,keep⟩ := MannaFirst.source (xf n)
  refine ⟨B,m,fun r h => ?_⟩
  by_cases e : r = 1
  · subst r
    have low : target n < -98 := by unfold target; omega
    rw [Utility,sc,(xs n).2.1] at h
    exact (low.not_ge (by exact_mod_cast h)).elim
  exact h.trans (keep r e)

lemma safeD : Protected D := by
  have sub : ({25} : Finset (Fin 38)) ⊆ allocation_bundle D 2 :=
    singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  obtain ⟨A,gain,pay,other⟩ := MixedManna.transfer v D 1 2 (by decide) {25} sub
  have v1 : v 1 25 = 22 := by
    unfold v
    rw [show table 1 25 = 22 from rfl]
    norm_num
  have v2 : v 2 25 = 12 := by
    unfold v
    rw [show table 2 25 = 12 from rfl]
    norm_num
  rw [sum_singleton,v1] at gain
  rw [sum_singleton,v2] at pay
  have up : Utility v D 1 < Utility v A 1 := by
    rw [Utility,Utility,gain]
    exact lt_add_of_pos_right _ (by norm_num)
  have high : -98 ≤ Utility v A 2 := by
    rw [Utility,pay,sc,ds.2.2]
    norm_num
  obtain ⟨B,m,better⟩ := MannaFirst.step df up (fun r i j => (other r i j).ge)
  refine ⟨B,m,fun r h => le_trans ?_ (better r)⟩
  by_cases e : r = 2
  · subst r
    exact high
  by_cases f : r = 1
  · subst r
    exact h.trans up.le
  exact h.trans (other r f e).ge

lemma gainX : ∃ B, move v (X 0) B ∧ Utility v (X 0) 0 < -98 ∧ -98 ≤ Utility v B 0 := by
  obtain ⟨A,_,empty,other⟩ := MixedManna.transfer v (X 0) 1 0 (by decide)
    (allocation_bundle (X 0) 0) (Subset.refl _)
  have zero : Utility v A 0 = 0 := by
    rw [Utility,empty]
    exact sub_self _
  have low : Utility v (X 0) 0 < -98 := by
    rw [Utility,sc,(xs 0).1]
    norm_num
  have high : -98 ≤ Utility v A 0 := by rw [zero]; norm_num
  obtain ⟨B,m,better⟩ := MannaFirst.step (xf 0) (low.trans_le high)
    (fun r i j => (other r j i).ge)
  exact ⟨B,m,low,high.trans (better 0)⟩

private lemma turnMove {A B : Assignment 38} (m : move v A B) :
    move v (demoTurn A) (demoTurn B) := by
  obtain ⟨p,i,j,f,g,w⟩ := m
  refine ⟨demoTurn_eff p,demoAgent i,demoAgent j,demoTurn_fail f,?_,?_⟩
  · rwa [demoTurn_util,demoTurn_util]
  intro a
  obtain ⟨u,rfl⟩ := demoAgent.surjective a
  rw [demoTurn_util,demoTurn_util]
  exact fun n m => w u (fun e => n (congrArg _ e)) (fun e => m (congrArg _ e))

private lemma turn3 (A : Assignment 38) : demoTurn (demoTurn (demoTurn A)) = A := by
  have h : ∀ i, demoAgent (demoAgent (demoAgent i)) = i := by decide +kernel
  have w : ∀ t, demoItem.symm (demoItem.symm (demoItem.symm t)) = t := by decide +kernel
  funext t
  simp only [demoTurn,h,w]

private lemma unturnMove {A B : Assignment 38} (m : move v (demoTurn A) (demoTurn B)) :
    move v A B := by
  simpa only [turn3] using turnMove (turnMove m)

lemma findBand (t : ℝ) (ht : -253 < t) (hb : t ≤ -99) :
    ∃ n, (lo n : ℝ) < t ∧ t ≤ (target n : ℝ) := by
  classical
  let Q := univ.filter fun n : Fin 14 => t ≤ (target n : ℝ)
  have last : (13 : Fin 14) ∈ Q := by
    simp only [Q,mem_filter,mem_univ,true_and,show target 13 = -99 by decide +kernel]
    simpa using hb
  have nh : Q.Nonempty := ⟨13,last⟩
  let n := Q.min' nh
  have nm : n ∈ Q := Q.min'_mem nh
  refine ⟨n,?_,(mem_filter.mp nm).2⟩
  have step : ∀ x : Fin 14, lo x = -253 ∨ ∃ m : Fin 14, m < x ∧ lo x = target m :=
    by decide +kernel
  rcases step n with h|⟨m,mn,h⟩
  · rw [h]
    simpa using ht
  rw [h]
  by_contra! g
  exact mn.not_ge (Q.min'_le m (mem_filter.mpr ⟨mem_univ _,g⟩))

lemma gainD (t : ℝ) (h : -253 < t) (d : t ≤ -99) :
    ∃ B, move v D B ∧ Utility v D 0 < t ∧ t ≤ Utility v B 0 := by
  let A : Assignment 38 := fun _ => 2
  have e : Utility v D 0 = -253 := eqD
  have a0 : Utility v A 0 = 0 := by simp [A,Utility,value,allocation_bundle]
  have a1 : Utility v A 1 = 0 := by simp [A,Utility,value,allocation_bundle]
  have up : Utility v D 1 < Utility v A 1 := by
    rw [a1,Utility,sc,ds.2.1]
    norm_num
  have w : ∀ r, r ≠ 1 → r ≠ 2 → Utility v D r ≤ Utility v A r := by
    intro r x y
    have er : r = 0 := by omega
    rw [er,e,a0]
    norm_num
  obtain ⟨B,g,z⟩ := MannaFirst.step df up w
  exact ⟨B,g,by rwa [e],le_trans (by rw [a0];linarith only [d]) (z 0)⟩

def covered (S : Finset (Assignment 38)) (r : Fin 3) (t : ℝ) : Prop :=
    (∃ A ∈ S, ∃ B, move v A B ∧ Utility v A r < t ∧ t ≤ Utility v B r) ∧
    (∃ A ∈ S, t ≤ Utility v A r ∧ ∀ B, move v A B → Utility v B r < t)

private lemma allCovered (S : Finset (Assignment 38)) (sx : ∀ n, X n ∈ S)
    (sd : D ∈ S) (closed : ∀ A ∈ S, demoTurn A ∈ S) (r : Fin 3) (t : ℝ)
    (ht : -253 < t) (hb : t ≤ -99) : covered S r t := by
  have a : ∃ A ∈ S, ∃ B, move v A B ∧ Utility v A 0 < t ∧ t ≤ Utility v B 0 :=
    ⟨D,sd,gainD t ht hb⟩
  obtain ⟨n,p,q⟩ := findBand t ht hb
  have b : ∃ A ∈ S, t ≤ Utility v A 1 ∧ ∀ B, move v A B → Utility v B 1 < t := by
    refine ⟨X n,sx n,?_,fun B m => ((mixed_manna_first_band_stops n).2.2.2.2 B m).trans_lt p⟩
    rwa [Utility,sc,(xs n).2.1]
  have turnA (i : Fin 3)
      (u : ∃ A ∈ S, ∃ B, move v A B ∧ Utility v A i < t ∧ t ≤ Utility v B i) :
      ∃ A ∈ S, ∃ B, move v A B ∧ Utility v A (demoAgent i) < t ∧ t ≤ Utility v B (demoAgent i) := by
    obtain ⟨A,m,B,f,x,y⟩ := u
    exact ⟨demoTurn A,closed A m,demoTurn B,turnMove f,
      by rwa [demoTurn_util],by rwa [demoTurn_util]⟩
  have turnB (i : Fin 3)
      (u : ∃ A ∈ S, t ≤ Utility v A i ∧ ∀ B, move v A B → Utility v B i < t) :
      ∃ A ∈ S, t ≤ Utility v A (demoAgent i) ∧ ∀ B, move v A B → Utility v B (demoAgent i) < t := by
    obtain ⟨A,m,x,y⟩ := u
    refine ⟨demoTurn A,closed A m,by rwa [demoTurn_util],?_⟩
    intro B
    obtain ⟨E,rfl⟩ := demoTurn_onto B
    rw [demoTurn_util]
    exact fun z => y E (unturnMove z)
  have a1 := turnA 0 a
  rw [ag0] at a1
  have a2 := turnA 1 a1
  rw [ag1] at a2
  have b2 := turnB 1 b
  rw [ag1] at b2
  have b0 := turnB 2 b2
  rw [ag2] at b0
  unfold covered
  obtain rfl|rfl|rfl := (show r = 0 ∨ r = 1 ∨ r = 2 by omega)
  · exact ⟨a,b0⟩
  · exact ⟨a1,b⟩
  · exact ⟨a2,b2⟩

lemma triple : ∃ S : Finset (Assignment 38), S.Nonempty ∧ (∀ A ∈ S, bad v A) ∧ bounds v S L ∧ opening v S ∧
    (∀ r t, -253 < t → t ≤ -99 → covered S r t) ∧
    (∀ i, ∃ A ∈ S, ∃ j, fails v A i j ∧ Utility v A i = -204) ∧
    low v S L 0 1 2 ∧ low v S L 1 2 0 ∧ low v S L 2 0 1 ∧ ∀ r, high v L r := by
  classical
  let S : Finset (Assignment 38) :=
    univ.filter (fun A => bad v A ∧ Protected A ∧ ∀ r, L r ≤ Utility v A r)
  have memS (A : Assignment 38) :
      A ∈ S ↔ bad v A ∧ Protected A ∧ ∀ r, L r ≤ Utility v A r := by
    simp only [S,mem_filter,mem_univ,true_and]
  have sx (n : Fin 14) : X n ∈ S := (memS _).mpr ⟨badX n,safeX n,floorX n⟩
  have sd : D ∈ S := (memS _).mpr ⟨badD,safeD,floorD⟩
  have closed (A) (m : A ∈ S) : demoTurn A ∈ S := by
    obtain ⟨e,u,l⟩ := (memS A).mp m
    obtain ⟨i,j,f⟩ := MannaFirst.fail_some e
    exact (memS _).mpr ⟨demoTurn_bad e.1 f,turnSafe u,demoTurn_floors l⟩
  have each (i : Fin 3) : ∃ A ∈ S, ∃ j, fails v A i j ∧ Utility v A i = -204 := by
    have t (i : Fin 3) (p : ∃ A ∈ S, ∃ j, fails v A i j ∧ Utility v A i = -204) :
        ∃ A ∈ S, ∃ j, fails v A (demoAgent i) j ∧ Utility v A (demoAgent i) = -204 := by
      obtain ⟨A,m,j,f,e⟩ := p
      exact ⟨demoTurn A,closed _ m,demoAgent j,demoTurn_fail f,by rwa [demoTurn_util]⟩
    have z : ∃ A ∈ S, ∃ j, fails v A 0 j ∧ Utility v A 0 = -204 := by
      refine ⟨X 0,sx 0,1,xf 0,?_⟩
      rw [Utility,sc,(xs 0).1]
      norm_num
    have z1 := t 0 z
    rw [ag0] at z1
    have z2 := t 1 z1
    rw [ag1] at z2
    obtain rfl|rfl|rfl := (show i = 0 ∨ i = 1 ∨ i = 2 by omega) <;> assumption
  have nextLow (i j k : Fin 3) (h : low v S L i j k) :
      low v S L (demoAgent i) (demoAgent j) (demoAgent k) := by
    obtain ⟨A,mA,p,f,t,l,w⟩ := h
    have m := (memS (demoTurn A)).mpr ⟨demoTurn_bad p f,turnSafe ((memS A).mp mA).2.1,demoTurn_floors l⟩
    refine ⟨demoTurn A,m,demoTurn_eff p,demoTurn_fail f,?_,demoTurn_floors l,?_⟩
    · rw [demoTurn_util]
      exact t
    intro B
    obtain ⟨C,rfl⟩ := demoTurn_onto B
    simp only [demoTurn_util]
    exact w C
  have nextFloor (r : Fin 3)
      (h : ∃ A ∈ S, outside v A r ∧ L r = Utility v A r) :
      ∃ A ∈ S, outside v A (demoAgent r) ∧ L (demoAgent r) = Utility v A (demoAgent r) := by
    obtain ⟨A,m,⟨i,j,f,n⟩,u⟩ := h
    obtain ⟨p,pr,l⟩ := (memS A).mp m
    have t := (memS (demoTurn A)).mpr ⟨demoTurn_bad p.1 f,turnSafe pr,demoTurn_floors l⟩
    refine ⟨demoTurn A,t,⟨demoAgent i,demoAgent j,demoTurn_fail f,
      fun e => n (demoAgent.injective e)⟩,?_⟩
    rw [demoTurn_util]
    exact u
  have f0 : ∃ A ∈ S, outside v A 0 ∧ L 0 = Utility v A 0 :=
    ⟨D,sd,⟨1,2,df,by decide⟩,eqD.symm⟩
  have l0 := low0 S (sx 0)
  have l1 := nextLow 0 1 2 l0
  rw [ag0,ag1,ag2] at l1
  have l2 := nextLow 1 2 0 l1
  rw [ag0,ag1,ag2] at l2
  have p2 : high v L 2 := ⟨D,effd,floorD,topD⟩
  refine ⟨S,⟨X 0,sx 0⟩,fun A m => ((memS A).mp m).1,?_,?_,allCovered S sx sd closed,each,l0,l1,l2,?_⟩
  · intro r
    refine ⟨fun A m _ => ((memS A).mp m).2.2 r,fun _ => ?_⟩
    have f1 := nextFloor 0 f0
    rw [ag0] at f1
    have f2 := nextFloor 1 f1
    rw [ag1] at f2
    obtain rfl|rfl|rfl := (show r = 0 ∨ r = 1 ∨ r = 2 by omega) <;> assumption
  · refine ⟨0,-98,⟨X 0,sx 0,gainX⟩,?_⟩
    intro A m
    obtain ⟨B,h,r⟩ := ((memS A).mp m).2.1
    exact ⟨B,h,r 0⟩
  intro r
  have p0 := demoTurn_high p2
  rw [ag2] at p0
  have p1 := demoTurn_high p0
  rw [ag0] at p1
  obtain rfl|rfl|rfl := (show r = 0 ∨ r = 1 ∨ r = 2 by omega) <;> assumption

lemma same : MannaCycle.same v := by
  refine ⟨fun t => decide (19 ≤ t),?_⟩
  have z : ∀ r t, if decide (19 ≤ t) then 0 ≤ table r t else table r t ≤ 0 := by decide +kernel
  intro i t
  have q := z i t
  unfold v
  split_ifs at q ⊢ <;> exact_mod_cast q

end CoverExample

open MannaFirst MannaGain MixedManna

theorem mixed_manna_first_lower_band :
    ∃ (v : Fin 3 → Fin 38 → ℝ) (S : Finset (MannaSplit.Assignment 38)) (L : Fin 3 → ℝ),
      MannaCycle.same v ∧ (¬ ∃ A, ∀ i, 0 ≤ Utility v A i) ∧
      S.Nonempty ∧ (∀ A ∈ S, bad v A) ∧ bounds v S L ∧ opening v S ∧ (∀ i, L i = -253) ∧
      (∀ i, ∃ A ∈ S, ∃ j, MannaSplit.fails v A i j ∧ Utility v A i = -204) ∧
      (∀ r t, -253 < t → t ≤ -99 →
        (∃ A ∈ S, ∃ B, move v A B ∧ Utility v A r < t ∧ t ≤ Utility v B r) ∧
        (∃ A ∈ S, t ≤ Utility v A r ∧ ∀ B, move v A B → Utility v B r < t)) ∧
      low v S L 0 1 2 ∧ low v S L 1 2 0 ∧ low v S L 2 0 1 ∧ ∀ r, high v L r := by
  obtain ⟨S,s,b,l,o,c,a,x,y,w,h⟩ := CoverExample.triple
  exact ⟨CoverExample.v,S,CoverExample.L,CoverExample.same,CoverExample.noJoint,s,b,l,o,
    fun _ => rfl,a,c,x,y,w,h⟩
