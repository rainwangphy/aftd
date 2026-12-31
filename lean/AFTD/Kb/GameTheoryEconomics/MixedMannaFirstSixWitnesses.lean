import AFTD.Prelude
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
# mixed_manna_first_six_witnesses

Topic: fair_division   Node: c30c7b09e014

Provenance: helper lemma. OP-13, IN-3693. Counterexample to the converse of the auxiliary mixed_manna_first_threshold_obstruction for common signs. The profile emerged from the grouped cyclic search with two source roles per chore. See 96732, 96738, 96740, 96741 and 96752.

There are three real additive agents on sixteen items with weakly common signs, no simultaneous nonnegative allocation and a nonempty family of efficient allocations failing EF1 that has a first gain threshold despite all six witnesses. The minimum utility for each agent at family members with an EF1 failure targeting someone else is −520. Each agent has an efficient allocation attaining its individual maximum while all utilities meet these floors. For each cyclic triple i,j,k a family member with a failure from i to j meets all floors and strictly beats the j floor. Every reassignment strictly improving i while weakly preserving k brings j to or below its floor. Yet some threshold on one agent is gained on a move from the family and its loss can be avoided on a move from each member. A move goes to an efficient allocation, strictly improving the source of a failed comparison and weakly preserving the agent outside it.
-/

namespace PeakExample
open Finset MixedManna MannaGain MannaFirst MannaSplit
def table : Fin 3 → Fin 16 → ℤ := ![
  ![-102,-102,-102,-361,-361,-361,-53,-53,-53,-563,101,101,0,0,30,30],
  ![-53,-53,-53,-102,-102,-102,-361,-361,-361,-563,30,30,101,101,0,0],
  ![-361,-361,-361,-53,-53,-53,-102,-102,-102,-563,0,0,30,30,101,101]]
noncomputable def v : Fin 3 → Fin 16 → ℝ := fun i t => table i t
def X : Assignment 16 := ![0,0,0,2,2,2,0,0,0,1,1,1,2,2,2,2]
def D : Assignment 16 := ![1,1,1,1,1,1,0,0,0,0,0,0,2,2,2,2]
def L : Fin 3 → ℝ := fun _ => -520
def score (A : Assignment 16) (i j : Fin 3) := ∑ t ∈ allocation_bundle A j, table i t
set_option maxHeartbeats 2200000

lemma box (a b c d e f g h i : ℤ)
    (aa : 0 ≤ a ∧ a ≤ 3) (bc : 0 ≤ b ∧ 0 ≤ c ∧ b+c ≤ 3)
    (de : 0 ≤ d ∧ 0 ≤ e ∧ d+e ≤ 3) (ff : 0 ≤ f ∧ f ≤ 1)
    (gg : 0 ≤ g ∧ g ≤ 2) (hh : 0 ≤ h ∧ h ≤ 2) (ii : 0 ≤ i ∧ i ≤ 2)
    (x : 0 ≤ 102*a-361*b+53*d+53*e-563*f+101*g+30*i)
    (y : -17 < -53*a-102*c-361*e+563*f-30*g+101*h)
    (z : 0 ≤ 53*b+53*c-102*d-30*h-101*i) :
    a = 0 ∧ b = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ i = 0 ∧ c = h := by
  have w : (d = 1 ∧ i = 0 ∧ b+c ≥ 2) ∨ (d = 0 ∧ i = 1 ∧ b+c ≥ 2) ∨
      (d = 0 ∧ i = 0) := by omega
  have cut : f = 0 := by
    by_contra! nf
    have ff' : f = 1 := by omega
    have ba : b = 0 := by omega
    have ee : e ≤ 1 := by omega
    have ab : a = 3 ∧ g = 2 := by omega
    omega
  have ee : e = 0 := by omega
  have bb : b = 0 := by
    by_contra! nb
    have q : a ≥ 1 := by omega
    have r : c ≤ 1 := by omega
    have t : b = 1 ∧ a ≥ 2 := by omega
    have u : c = 0 := by omega
    omega
  have dd : d = 0 ∧ i = 0 := by omega
  have ch : h ≤ c := by omega
  omega

lemma sc (A : Assignment 16) (i j : Fin 3) : value v A i j = (score A i j : ℝ) := by
  simp only [value,v,score,Int.cast_sum]

abbrev Obj := Fin 16
abbrev Player := Fin 3
abbrev slot := Obj → Player → ℤ
def cash (i : Player) : slot := fun t r => if r = i then table i t else 0
def ref (i : Player) : Obj → ℤ := fun t => cash i t (X t)
def sumAt (A : Assignment 16) (f : slot) : ℤ := ∑ t, f t (A t)

lemma asSum (A : Assignment 16) (i : Player) : score A i i = sumAt A (cash i) := by
  simp only [score,allocation_bundle,sum_filter,cash,sumAt]

def ua : slot := fun t r => if (t < 3) ∧ r ≠ 0 then 1 else 0
def ub : slot := fun t r => if (3 ≤ t ∧ t < 6) ∧ r = 0 then 1 else 0
def uc : slot := fun t r => if (3 ≤ t ∧ t < 6) ∧ r = 1 then 1 else 0
def ud : slot := fun t r => if (6 ≤ t ∧ t < 9) ∧ r = 2 then 1 else 0
def ue : slot := fun t r => if (6 ≤ t ∧ t < 9) ∧ r = 1 then 1 else 0
def uf : slot := fun t r => if (t = 9) ∧ r = 0 then 1 else 0
def ug : slot := fun t r => if (10 ≤ t ∧ t < 12) ∧ r = 0 then 1 else 0
def uh : slot := fun t r => if (12 ≤ t ∧ t < 14) ∧ r ≠ 2 then 1 else 0
def ui : slot := fun t r => if (14 ≤ t) ∧ r ≠ 2 then 1 else 0
def uz : slot := fun t r => if (t < 3 ∨ t = 9) ∧ r = 2 then 1 else 0

lemma nonnegAt (f : slot) (hf : ∀ t r, 0 ≤ f t r) (A : Assignment 16) : 0 ≤ sumAt A f :=
  sum_nonneg fun t _ => hf t (A t)
lemma boundAt (f : slot) (u : Obj → ℤ) (b : ℤ) (hf : ∀ t r, f t r ≤ u t)
    (n : ∑ t, u t = b) (A : Assignment 16) : sumAt A f ≤ b :=
  (sum_le_sum fun t _ => hf t (A t)).trans_eq n

lemma compare0 (A : Assignment 16) :
    score A 0 0 - (-465) ≤
      102*(sumAt A ua)-361*(sumAt A ub)+53*(sumAt A ud)+53*(sumAt A ue)-563*(sumAt A uf)+101*(sumAt A ug)+30*(sumAt A ui) := by
  have hh : ∀ t r, cash 0 t r - ref 0 t ≤ 102*(ua t r)-361*(ub t r)+53*(ud t r)+53*(ue t r)-563*(uf t r)+101*(ug t r)+30*(ui t r) := by decide +kernel
  have e := sum_le_sum (s:=univ) fun t _ => hh t (A t)
  have b : ∑ t, ref 0 t = (-465) := by decide +kernel
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,b] at e
  rw [asSum]
  exact e

lemma compare1 (A : Assignment 16) :
    score A 1 1 - (-503) ≤
      -53*(sumAt A ua)-102*(sumAt A uc)-361*(sumAt A ue)+563*(sumAt A uf)-30*(sumAt A ug)+101*(sumAt A uh)+563*(sumAt A uz) := by
  have hh : ∀ t r, cash 1 t r - ref 1 t ≤ -53*(ua t r)-102*(uc t r)-361*(ue t r)+563*(uf t r)-30*(ug t r)+101*(uh t r)+563*(uz t r) := by decide +kernel
  have e := sum_le_sum (s:=univ) fun t _ => hh t (A t)
  have b : ∑ t, ref 1 t = (-503) := by decide +kernel
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,b] at e
  rw [asSum]
  exact e

lemma compare2 (A : Assignment 16) :
    score A 2 2 - (103) ≤
      53*(sumAt A ub)+53*(sumAt A uc)-102*(sumAt A ud)-30*(sumAt A uh)-101*(sumAt A ui)-361*(sumAt A uz) := by
  have hh : ∀ t r, cash 2 t r - ref 2 t ≤ 53*(ub t r)+53*(uc t r)-102*(ud t r)-30*(uh t r)-101*(ui t r)-361*(uz t r) := by decide +kernel
  have e := sum_le_sum (s:=univ) fun t _ => hh t (A t)
  have b : ∑ t, ref 2 t = (103) := by decide +kernel
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,b] at e
  rw [asSum]
  exact e

lemma tight (A : Assignment 16)
    (p : -465 ≤ score A 0 0) (q : -520 < score A 1 1) (r : 103 ≤ score A 2 2) :
    score A 0 0 = -465 ∧ score A 1 1 ≤ -503 ∧ (score A 1 1 = -503 → score A 2 2 = 103) := by
  have ua0 := nonnegAt ua (by decide +kernel) A
  have ub0 := nonnegAt ub (by decide +kernel) A
  have uc0 := nonnegAt uc (by decide +kernel) A
  have ud0 := nonnegAt ud (by decide +kernel) A
  have ue0 := nonnegAt ue (by decide +kernel) A
  have uf0 := nonnegAt uf (by decide +kernel) A
  have ug0 := nonnegAt ug (by decide +kernel) A
  have uh0 := nonnegAt uh (by decide +kernel) A
  have ui0 := nonnegAt ui (by decide +kernel) A
  have uz0 := nonnegAt uz (by decide +kernel) A
  have ua1 := boundAt ua (fun t => if t < 3 then 1 else 0) 3 (by decide +kernel) (by decide +kernel) A
  have ub1 : sumAt A ub + sumAt A uc ≤ 3 := by
    unfold sumAt
    rw [← sum_add_distrib]
    exact boundAt (fun t r => ub t r + uc t r) (fun t => if 3 ≤ t ∧ t < 6 then 1 else 0) 3 (by decide +kernel) (by decide +kernel) A
  have ud1 : sumAt A ud + sumAt A ue ≤ 3 := by
    unfold sumAt
    rw [← sum_add_distrib]
    exact boundAt (fun t r => ud t r + ue t r) (fun t => if 6 ≤ t ∧ t < 9 then 1 else 0) 3 (by decide +kernel) (by decide +kernel) A
  have uf1 := boundAt uf (fun t => if t = 9 then 1 else 0) 1 (by decide +kernel) (by decide +kernel) A
  have ug1 := boundAt ug (fun t => if 10 ≤ t ∧ t < 12 then 1 else 0) 2 (by decide +kernel) (by decide +kernel) A
  have uh1 := boundAt uh (fun t => if 12 ≤ t ∧ t < 14 then 1 else 0) 2 (by decide +kernel) (by decide +kernel) A
  have ui1 := boundAt ui (fun t => if 14 ≤ t then 1 else 0) 2 (by decide +kernel) (by decide +kernel) A
  have x := compare0 A
  have y := compare1 A
  have z := compare2 A
  have zz : sumAt A uz = 0 := by omega
  rw [zz] at y z
  obtain ⟨ga,gb,gd,ge,gf,gg,gi,gc⟩ := box (sumAt A ua) (sumAt A ub) (sumAt A uc)
    (sumAt A ud) (sumAt A ue) (sumAt A uf) (sumAt A ug) (sumAt A uh) (sumAt A ui)
    ⟨ua0,ua1⟩ ⟨ub0,uc0,ub1⟩ ⟨ud0,ue0,ud1⟩ ⟨uf0,uf1⟩ ⟨ug0,ug1⟩ ⟨uh0,uh1⟩ ⟨ui0,ui1⟩
    (by omega) (by omega) (by omega)
  omega

lemma cap (A : Assignment 16) (w : ℤ) (f : Obj → ℤ) (b : ℤ)
    (h : ∀ t r, cash 0 t r + cash 1 t r + w * cash 2 t r ≤ f t)
    (e : ∑ t, f t = b) :
    score A 0 0 + score A 1 1 + w * score A 2 2 ≤ b := by
  have hp := (sum_le_sum (s:=univ) fun t _ => h t (A t)).trans_eq e
  simp only [sum_add_distrib,← mul_sum] at hp
  rw [asSum,asSum,asSum]
  exact hp

lemma topd (A : Assignment 16) : Utility v A 2 ≤ Utility v D 2 := by
  rw [Utility,Utility,sc,sc,asSum,asSum]
  apply Int.cast_le.mpr
  have p : ∀ t r, cash 2 t r ≤ cash 2 t (D t) := by decide +kernel
  exact sum_le_sum fun t _ => p t (A t)

lemma effd : efficient v D := by
  rintro ⟨A,h,i,better⟩
  have b := cap A 16 (fun t => cash 0 t (D t) + cash 1 t (D t) + 16 * cash 2 t (D t))
    3207 (by decide +kernel) (by decide +kernel)
  have z : score D 0 0 = -520 ∧ score D 1 1 = -465 ∧ score D 2 2 = 262 := by decide +kernel
  simp only [sc,Int.cast_le,Int.cast_lt] at h better
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  obtain rfl | rfl | rfl := (show i = 0 ∨ i = 1 ∨ i = 2 by omega) <;> omega

lemma effx : efficient v X := by
  rintro ⟨A,h,i,better⟩
  have z : score X 0 0 = -465 ∧ score X 1 1 = -503 ∧ score X 2 2 = 103 := by decide +kernel
  simp only [sc,Int.cast_le,Int.cast_lt] at h better
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  obtain ⟨x,y,t⟩ := tight A (by omega) (by omega) (by omega)
  have end2 := t (by omega)
  obtain rfl | rfl | rfl := (show i = 0 ∨ i = 1 ∨ i = 2 by omega) <;> omega

lemma stopx (B : Assignment 16) :
    Utility v X 0 < Utility v B 0 → Utility v X 2 ≤ Utility v B 2 → Utility v B 1 ≤ L 1 := by
  simp only [Utility,sc,Int.cast_le,Int.cast_lt,L]
  intro x z
  have w : score X 0 0 = -465 ∧ score X 2 2 = 103 := by decide +kernel
  have q : score B 1 1 ≤ -520 := by
    by_contra! g
    have t := tight B (by omega) g (by omega)
    omega
  exact_mod_cast q

lemma noJoint : ¬ ∃ A, ∀ i, 0 ≤ Utility v A i := by
  rintro ⟨A,h⟩
  have b := cap A 1 (fun t => if t < 9 then -53 else if t = 9 then -563 else 101) (-434)
    (by decide +kernel) (by decide +kernel)
  have p (i) : 0 ≤ score A i i := by
    have t := h i
    rw [Utility,sc] at t
    exact_mod_cast t
  linarith only [b,p 0,p 1,p 2]

lemma special_fail (A : Assignment 16) (i j : Fin 3) (a b : ℤ)
    (ha : score A i i = a) (hb : score A i j = b)
    (h : a < b ∧ ∀ t : Fin 16, a - (if A t = i then table i t else 0) <
      b - (if A t = j then table i t else 0)) : fails v A i j := by
  refine ⟨?_,?_⟩
  · rw [sc,sc,ha,hb]
    exact_mod_cast h.1
  intro t _
  rw [erase_value,erase_value,sc,sc,ha,hb]
  unfold v
  have z := h.2 t
  split_ifs at z ⊢ <;> exact_mod_cast z

lemma special_X : fails v X 0 1 :=
  special_fail X 0 1 (-465) (-361) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma ex_failD : fails v D 1 2 :=
  special_fail D 1 2 (-465) 202 (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma special_floor (A : Assignment 16) (h : ∀ r, (-520 : ℤ) ≤ score A r r) :
    ∀ r, L r ≤ Utility v A r := by
  intro r
  rw [Utility,sc]
  unfold L
  exact_mod_cast h r

lemma ex_low (S : Finset (Assignment 16)) (x : X ∈ S) : low v S L 0 1 2 := by
  refine ⟨X,x,effx,special_X,?_,special_floor X (by decide +kernel),stopx⟩
  rw [Utility,sc]
  unfold L
  exact_mod_cast (show (-520 : ℤ) < score X 1 1 by decide +kernel)

lemma ex_peak : efficient v D ∧ (∀ r, L r ≤ Utility v D r) ∧ (∀ A, Utility v A 2 ≤ Utility v D 2) :=
  ⟨effd,special_floor D (by decide +kernel),topd⟩

lemma special_bad (A : Assignment 16) (eff : efficient v A) {i j : Fin 3}
    (f : fails v A i j) : bad v A := by
  refine ⟨eff,?_⟩
  unfold fair
  push Not
  exact ⟨i,j,f⟩

lemma ex_badX : bad v X := special_bad X effx special_X

lemma ex_badD : bad v D := special_bad D effd ex_failD

lemma ex_eqD : Utility v D 0 = L 0 := by
  rw [Utility,sc]
  unfold L
  exact_mod_cast (show score D 0 0 = (-520 : ℤ) by decide +kernel)

-- Rotate both three-element chore classes and two-element good classes,
-- leaving the common chore fixed.
private def demoAgent : Equiv.Perm (Fin 3) where
  toFun := ![1,2,0]
  invFun := ![2,0,1]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

private def demoItem : Equiv.Perm (Fin 16) where
  toFun := ![3,4,5,6,7,8,0,1,2,9,12,13,14,15,10,11]
  invFun := ![6,7,8,0,1,2,3,4,5,9,14,15,10,11,12,13]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

private def demoTurn (A : Assignment 16) : Assignment 16 :=
  fun t => demoAgent (A (demoItem.symm t))

private lemma demoTurn_at (A : Assignment 16) (t : Fin 16) :
    demoTurn A (demoItem t) = demoAgent (A t) := by
  simp only [demoTurn,Equiv.symm_apply_apply]

private lemma demoTurn_onto (B : Assignment 16) : ∃ A, demoTurn A = B := by
  refine ⟨fun t => demoAgent.symm (B (demoItem t)),?_⟩
  funext t
  simp only [demoTurn,Equiv.apply_symm_apply]

private lemma demoTurn_row (i : Fin 3) (t : Fin 16) :
    v (demoAgent i) (demoItem t) = v i t := by
  have h : ∀ r g, table (demoAgent r) (demoItem g) = table r g := by decide +kernel
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i t)

private lemma demoTurn_value (A : Assignment 16) (i j : Fin 3) :
    value v (demoTurn A) (demoAgent i) (demoAgent j) = value v A i j := by
  simp only [value,allocation_bundle,sum_filter]
  rw [← Equiv.sum_comp demoItem
    (fun t => if demoTurn A t = demoAgent j then v (demoAgent i) t else 0)]
  apply sum_congr rfl
  intro t _
  simp only [demoTurn_at,Equiv.apply_eq_iff_eq,demoTurn_row]

private lemma demoTurn_util (A : Assignment 16) (i : Fin 3) :
    Utility v (demoTurn A) (demoAgent i) = Utility v A i :=
  demoTurn_value A i i

private lemma demoTurn_fail {A : Assignment 16} {i j : Fin 3} (f : fails v A i j) :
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

private lemma demoTurn_eff {A : Assignment 16} (p : efficient v A) :
    efficient v (demoTurn A) := by
  rintro ⟨B,q,r,h⟩
  obtain ⟨C,rfl⟩ := demoTurn_onto B
  obtain ⟨i,rfl⟩ := demoAgent.surjective r
  rw [demoTurn_value,demoTurn_value] at h
  refine p ⟨C,fun j => ?_,i,h⟩
  simpa only [demoTurn_value] using q (demoAgent j)

private lemma demoTurn_floors {A : Assignment 16} (a : ∀ r, L r ≤ Utility v A r) :
    ∀ r, L r ≤ Utility v (demoTurn A) r := by
  intro r
  obtain ⟨i,rfl⟩ := demoAgent.surjective r
  rw [demoTurn_util]
  exact a i

private lemma demoTurn_bad {A : Assignment 16} {i j : Fin 3}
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

def Protected (A : Assignment 16) : Prop :=
  ∃ B, move v A B ∧ ∀ r, -465 ≤ Utility v A r → -465 ≤ Utility v B r

private lemma turnSafe {A : Assignment 16} (h : Protected A) :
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

lemma safeX : Protected X := by
  obtain ⟨B,q,_,r⟩ := MannaFirst.source special_X
  refine ⟨B,q,fun t h => ?_⟩
  by_cases e : t = 1
  · subst t
    have eq : score X 1 1 = -503 := by decide +kernel
    rw [Utility,sc,eq] at h
    norm_num at h
  exact h.trans (r t e)

lemma safeD : Protected D := by
  let B := demoTurn (demoTurn X)
  have t0 : Utility v D 0 = -520 := ex_eqD
  have t1 : Utility v D 1 = -465 := by
    rw [Utility,sc,show score D 1 1 = -465 by decide +kernel]
    norm_num
  have h0 : Utility v B 0 = -503 := by
    rw [Utility,sc,show score B 0 0 = -503 by decide +kernel]
    norm_num
  have h1 : Utility v B 1 = 103 := by
    rw [Utility,sc,show score B 1 1 = 103 by decide +kernel]
    norm_num
  have h2 : Utility v B 2 = -465 := by
    rw [Utility,sc,show score B 2 2 = -465 by decide +kernel]
    norm_num
  refine ⟨B,⟨demoTurn_eff (demoTurn_eff effx),1,2,ex_failD,by rw [t1,h1];norm_num,?_⟩,?_⟩
  · intro r u v'
    have er : r = 0 := by omega
    rw [er,t0,h0]
    norm_num
  intro r
  obtain rfl | rfl | rfl := (show r = 0 ∨ r = 1 ∨ r = 2 by omega) <;> norm_num [t0,h1,h2]

lemma gainD : ∃ B, move v D B ∧ Utility v D 0 < -465 ∧ -465 ≤ Utility v B 0 := by
  let A : Assignment 16 := fun _ => 2
  have d0 : Utility v D 0 = -520 := ex_eqD
  have d1 : Utility v D 1 = -465 := by
    rw [Utility,sc,show score D 1 1 = -465 by decide +kernel]
    norm_num
  have a0 : Utility v A 0 = 0 := by simp [A,Utility,value,allocation_bundle]
  have a1 : Utility v A 1 = 0 := by simp [A,Utility,value,allocation_bundle]
  have w : ∀ r, r ≠ 1 → r ≠ 2 → Utility v D r ≤ Utility v A r := by
    intro r x y
    have e : r = 0 := by omega
    rw [e,d0,a0]
    norm_num
  obtain ⟨B,g,e⟩ := MannaFirst.step ex_failD (B:=A) (by rw [d1,a1];norm_num) w
  exact ⟨B,g,by rw [d0];norm_num,le_trans (by rw [a0];norm_num) (e 0)⟩

lemma triple : ∃ S : Finset (Assignment 16), S.Nonempty ∧ (∀ A ∈ S, bad v A) ∧ bounds v S L ∧ opening v S ∧
    low v S L 0 1 2 ∧ low v S L 1 2 0 ∧ low v S L 2 0 1 ∧ ∀ r, high v L r := by
  classical
  let S : Finset (Assignment 16) :=
    univ.filter (fun A => bad v A ∧ Protected A ∧ ∀ r, L r ≤ Utility v A r)
  have memS (A : Assignment 16) :
      A ∈ S ↔ bad v A ∧ Protected A ∧ ∀ r, L r ≤ Utility v A r := by
    simp only [S,mem_filter,mem_univ,true_and]
  have sx : X ∈ S := by
    obtain ⟨A,h,_,_,_,l,_⟩ := ex_low {X} (mem_singleton_self X)
    have eq := mem_singleton.mp h
    subst A
    exact (memS X).mpr ⟨ex_badX,safeX,l⟩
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
    ⟨D,(memS D).mpr ⟨ex_badD,safeD,ex_peak.2.1⟩,⟨1,2,ex_failD,by decide⟩,ex_eqD.symm⟩
  have l0 := ex_low S sx
  have l1 : low v S L 1 2 0 := nextLow 0 1 2 l0
  have p2 : high v L 2 := ⟨D,ex_peak⟩
  refine ⟨S,⟨X,sx⟩,fun A m => ((memS A).mp m).1,?_,?_,l0,l1,nextLow 1 2 0 l1,?_⟩
  · intro r
    refine ⟨fun A m _ => ((memS A).mp m).2.2 r,fun _ => ?_⟩
    fin_cases r
    · exact f0
    · exact nextFloor 0 f0
    · exact nextFloor 1 (nextFloor 0 f0)
  · refine ⟨0,-465,⟨D,(memS D).mpr ⟨ex_badD,safeD,ex_peak.2.1⟩,gainD⟩,?_⟩
    intro A m
    obtain ⟨B,h,r⟩ := ((memS A).mp m).2.1
    exact ⟨B,h,r 0⟩
  intro r
  fin_cases r
  · exact demoTurn_high p2
  · exact demoTurn_high (demoTurn_high p2)
  · exact p2

lemma same : MannaCycle.same v := by
  refine ⟨fun t => decide (10 ≤ t),?_⟩
  have z : ∀ r t, if decide (10 ≤ t) then 0 ≤ table r t else table r t ≤ 0 := by decide +kernel
  intro i t
  have q := z i t
  unfold v
  split_ifs at q ⊢ <;> exact_mod_cast q

end PeakExample
open MannaFirst MannaGain

theorem mixed_manna_first_six_witnesses :
    ∃ (v : Fin 3 → Fin 16 → ℝ) (S : Finset (MannaSplit.Assignment 16)) (L : Fin 3 → ℝ),
      MannaCycle.same v ∧ (¬ ∃ A, ∀ i, 0 ≤ Utility v A i) ∧
      S.Nonempty ∧ (∀ A ∈ S, bad v A) ∧ bounds v S L ∧ opening v S ∧ (∀ i, L i = -520) ∧
      low v S L 0 1 2 ∧ low v S L 1 2 0 ∧ low v S L 2 0 1 ∧ ∀ r, high v L r := by
  obtain ⟨S,s,b,l,o,x,y,w,h⟩ := PeakExample.triple
  exact ⟨PeakExample.v,S,PeakExample.L,PeakExample.same,PeakExample.noJoint,s,b,l,o,fun _ => rfl,x,y,w,h⟩
