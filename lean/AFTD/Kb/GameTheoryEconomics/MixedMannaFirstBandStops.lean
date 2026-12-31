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
# mixed_manna_first_band_stops

Topic: fair_division   Node: a6ac725030d5

Provenance: helper lemma. OP-13, IN-3693. Obstruction to choosing a first test from the lower levels in mixed_manna_first_gain. Extends the six-witness calculation by including the gains and unavoidable losses from a sequence of redistributions of parked goods. See 96790, 96793, 96811, 96822, 96824 and 96829.

For the stated profile on 38 items, there are fourteen specified unfair efficient assignments X(n), n from zero through thirteen. Agent zero fails EF1 against agent one and has utility −204. Writing n=2a+b with b equal to zero or one, agent one receives −241+22a+10b. Every move to an efficient assignment that strictly improves the source of any failed comparison and weakly preserves the remaining agent gives agent one at most −253+22a+12b.
-/

namespace CoverExample
open Finset MixedManna MannaGain MannaFirst MannaSplit
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
def table (i : Fin 3) (t : Fin 38) : ℤ :=
  if t.val < 6 then ![-22,-12,-1000] i
  else if t.val < 12 then ![-1000,-22,-12] i
  else if t.val < 18 then ![-12,-1000,-22] i
  else if t.val = 18 then -313
  else if t.val < 25 then ![22,12,0] i
  else if t.val < 31 then ![0,22,12] i
  else if t.val < 37 then ![12,0,22] i
  else 10
noncomputable def v : Fin 3 → Fin 38 → ℝ := fun i t => table i t
def X (n : Fin 14) (t : Fin 38) : Fin 3 :=
  if t.val < 6 then 0 else if t.val < 12 then 2 else if t.val < 18 then 0
  else if t.val < 25 + n.val / 2 then 1
  else if t.val = 37 ∧ n.val % 2 = 1 then 1 else 2
def D (t : Fin 38) : Fin 3 := if t.val < 12 then 1 else if t.val < 25 then 0 else 2
def L : Fin 3 → ℝ := fun _ => -253
def lo (n : Fin 14) : ℤ := -253 + 22 * ((n.val / 2 : ℕ) : ℤ) + 12 * ((n.val % 2 : ℕ) : ℤ)
def target (n : Fin 14) : ℤ := -241 + 22 * ((n.val / 2 : ℕ) : ℤ) + 10 * ((n.val % 2 : ℕ) : ℤ)
def park (n : Fin 14) : ℤ := 142 - 12 * ((n.val / 2 : ℕ) : ℤ) - 10 * ((n.val % 2 : ℕ) : ℤ)
def score (A : Assignment 38) (i j : Fin 3) := ∑ t ∈ allocation_bundle A j, table i t
lemma sc (A : Assignment 38) (i j : Fin 3) : value v A i j = (score A i j : ℝ) := by
  simp only [value,v,score,Int.cast_sum]

def bonus (c g i : Fin 3) : ℤ := (if g = i then 10 else 0) - (if c = i then 313 else 0)

lemma trap (a b c d : ℤ) (C G : Fin 3)
    (ha : 0 ≤ a ∧ a ≤ 12) (hc : 0 ≤ c) (hd : 0 ≤ d ∧ d ≤ 1)
    (x : 0 ≤ 22*a+12*c+bonus C G 0)
    (y : 0 < 22*b-12*a+325-12*d+bonus C G 1)
    (z : 0 ≤ -22*c-12*b-10+10*d+bonus C G 2) :
    22*a+12*c+bonus C G 0 = 0 ∧ 22*b-12*a+313-10*d+bonus C G 1 = 0 ∧
    -22*c-12*b-10+10*d+bonus C G 2 = 0 := by
  unfold bonus at *
  obtain rfl | rfl | rfl := (show C = 0 ∨ C = 1 ∨ C = 2 by omega) <;>
    obtain rfl | rfl | rfl := (show G = 0 ∨ G = 1 ∨ G = 2 by omega) <;>
    norm_num at x y z ⊢ <;> try omega
  all_goals
    have e : d = 0 ∨ d = 1 := by omega
    rcases e with rfl | rfl <;> try omega
  all_goals
    obtain ⟨ha1,ha2⟩ := ha
    interval_cases a <;> omega

lemma iso (a b c : ℤ) (C G : Fin 3)
    (ha : -6 ≤ a ∧ a ≤ 6) (hb : -6 ≤ b) (hc : c ≤ 6)
    (x : -253 ≤ 22*a-12*c+bonus C G 0)
    (y : -204 ≤ 22*b-12*a+bonus C G 1)
    (z : 214 ≤ 22*c-12*b+bonus C G 2) :
    22*a-12*c+bonus C G 0 = -253 ∧ 22*b-12*a+bonus C G 1 = -204 ∧
    22*c-12*b+bonus C G 2 = 214 := by
  unfold bonus at *
  obtain rfl | rfl | rfl := (show C = 0 ∨ C = 1 ∨ C = 2 by omega) <;>
    obtain rfl | rfl | rfl := (show G = 0 ∨ G = 1 ∨ G = 2 by omega) <;>
    norm_num at x y z ⊢ <;> omega

abbrev slot := Fin 38 → Fin 3 → ℤ
def cash (i : Fin 3) : slot := fun t r => if r = i then table i t else 0
def price (i : Fin 3) (t : Fin 38) : ℤ := max 0 (table i t)
def line (i : Fin 3) : slot := fun t r =>
  if i = r then
    if t.val < 18 ∧ t.val / 6 = i.val then -1
    else if 19 ≤ t.val ∧ t.val < 37 ∧ (t.val - 19)/6 = i.val then 1 else 0
  else 0
def net (A : Assignment 38) (i : Fin 3) : ℤ := ∑ t, line i t (A t)
def extra (i : Fin 3) : slot := fun t r =>
  if t = 18 then (if r = i then -313 else 0)
  else if t = 37 then (if r = i then 10 else 0) else 0

lemma asSum (A : Assignment 38) (i : Fin 3) : score A i i = ∑ t, cash i t (A t) := by
  simp only [score,allocation_bundle,sum_filter,cash]

lemma cap (A : Assignment 38) (i : Fin 3) :
    score A i i ≤ 214 ∧ ∀ t, score A i i ≤ 214 + cash i t (A t) := by
  rw [asSum]
  have q : ∀ r, ∑ t, price r t = 214 := by decide +kernel
  have h : ∀ r t j, price r t - cash r t j ≥ 0 := by decide +kernel
  have e : ∑ t, (price i t - cash i t (A t)) = 214 - ∑ t, cash i t (A t) := by
    rw [sum_sub_distrib,q]
  constructor
  · have w := sum_nonneg (s:=univ) fun t _ => h i t (A t)
    rw [e] at w
    omega
  intro t
  have w := single_le_sum (f:=fun x => price i x - cash i x (A x))
    (fun x _ => h i x (A x)) (mem_univ t)
  rw [e] at w
  have pp : 0 ≤ price i t := le_max_left _ _
  omega

lemma netBound (A : Assignment 38) (i : Fin 3) : -6 ≤ net A i ∧ net A i ≤ 6 := by
  let mn := fun (r : Fin 3) (t : Fin 38) => min (line r t r) 0
  let mx := fun (r : Fin 3) (t : Fin 38) => max (line r t r) 0
  have b : ∀ r t s, mn r t ≤ line r t s ∧ line r t s ≤ mx r t := by decide +kernel
  have ns : ∀ r, (∑ t, mn r t) = -6 ∧ (∑ t, mx r t) = 6 := by decide +kernel
  exact ⟨(ns i).1.ge.trans (sum_le_sum fun t _ => (b i t (A t)).1),
    (sum_le_sum fun t _ => (b i t (A t)).2).trans_eq (ns i).2⟩

lemma extraSum (A : Assignment 38) (i : Fin 3) :
    (∑ t, extra i t (A t)) = bonus (A 18) (A 37) i := by
  have one (t : Fin 38) : extra i t (A t) =
      (if t = 37 then (if A 37 = i then (10:ℤ) else 0) else 0) -
      (if t = 18 then (if A 18 = i then 313 else 0) else 0) := by
    by_cases x : t = 18
    · subst t
      by_cases w : A 18 = i <;> simp [extra,w]
    by_cases y : t = 37
    · subst t
      simp [extra]
    simp [extra,x,y]
  simp_rw [one]
  simp [sum_sub_distrib,bonus]

lemma project (A : Assignment 38) (fl : ∀ r, -253 ≤ score A r r) (i k : Fin 3)
    (cyc : (i = 0 ∧ k = 2) ∨ (i = 1 ∧ k = 0) ∨ (i = 2 ∧ k = 1)) :
    score A i i ≤ 22 * net A i - 12 * net A k + bonus (A 18) (A 37) i := by
  have b : ∀ t r, -467 ≤ table r t →
      cash i t r ≤ (22 * line i t r - 12 * line k t r + extra i t r + 12 * line k t k) := by
    rcases cyc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have ok (t) : -467 ≤ table (A t) t := by
    have p := (cap A (A t)).2 t
    have w := fl (A t)
    simp only [cash,if_true] at p
    omega
  have y := sum_le_sum (s:=univ) fun t _ => b t (A t) (ok t)
  have cancel : ∀ l, (∑ t, line l t l) = 0 := by decide +kernel
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,extraSum,cancel,mul_zero,add_zero] at y
  rw [asSum]
  exact y

lemma floors {A : Assignment 38} (x : -253 ≤ score A 0 0)
    (y : -253 ≤ score A 1 1) (z : -253 ≤ score A 2 2) : ∀ r, -253 ≤ score A r r := by
  intro r
  obtain rfl | rfl | rfl := (show r = 0 ∨ r = 1 ∨ r = 2 by omega) <;> assumption

lemma tight (A : Assignment 38) (n : Fin 14) (x : -204 ≤ score A 0 0)
    (y : lo n < score A 1 1) (z : park n ≤ score A 2 2) :
    score A 0 0 = -204 ∧ score A 1 1 ≤ target n ∧ score A 2 2 = park n := by
  have r : 0 ≤ ((n.val / 2 : ℕ) : ℤ) ∧ ((n.val / 2 : ℕ) : ℤ) ≤ 6 ∧
      0 ≤ ((n.val % 2 : ℕ) : ℤ) ∧ ((n.val % 2 : ℕ) : ℤ) ≤ 1 := by omega
  unfold lo at y
  unfold park at z
  have fl := floors (A:=A) (by omega) (by omega) (by omega)
  have a := project A fl 0 2 (by decide)
  have b := project A fl 1 0 (by decide)
  have c := project A fl 2 1 (by decide)
  have p := netBound A 0
  have q := netBound A 2
  have w := trap (net A 0 + 6) (net A 1 - ((n.val / 2 : ℕ) : ℤ))
    (6 - net A 2) ((n.val % 2 : ℕ) : ℤ) (A 18) (A 37)
    (by omega) (by omega) r.2.2 (by omega) (by omega) (by omega)
  unfold target park
  omega

-- Only the six Q₁ items and the last good can change owner. Compute the
-- change from X 0 symbolically, using the length of a single interval.
private def shiftPay (j : Fin 3) (a : ℤ) : ℤ :=
  (if (1 : Fin 3) = j then a else 0) - (if (2 : Fin 3) = j then a else 0)

private lemma shiftScore (n : Fin 14) (i j : Fin 3) :
    score (X n) i j = score (X 0) i j +
      ((n.val / 2 : ℕ) : ℤ) * shiftPay j (![0,22,12] i) +
      ((n.val % 2 : ℕ) : ℤ) * shiftPay j 10 := by
  let a : Fin 38 := ⟨25, by decide⟩
  let b : Fin 38 := ⟨25 + n.val / 2, by omega⟩
  let S := Finset.Ico a b
  have mem (t : Fin 38) : t ∈ S ↔ 25 ≤ t.val ∧ t.val < 25 + n.val / 2 :=
    show t ∈ Finset.Ico a b ↔ a ≤ t ∧ t < b from Finset.mem_Ico
  have cnt : S.card = n.val / 2 := by
    unfold S
    rw [Fin.card_Ico]
    change 25 + n.val / 2 - 25 = n.val / 2
    omega
  have first (w : ℤ) : (∑ t : Fin 38, if t ∈ S then w else 0) =
      ((n.val / 2 : ℕ) : ℤ) * w := by
    have eq : univ.filter (fun t : Fin 38 => t ∈ S) = S := by ext; simp
    rw [← sum_filter, eq, sum_const, cnt, nsmul_eq_mul]
  have last (w : ℤ) : (∑ t : Fin 38, if t = 37 then
      (if n.val % 2 = 1 then w else 0) else 0) = ((n.val % 2 : ℕ) : ℤ) * w := by
    rcases show n.val % 2 = 0 ∨ n.val % 2 = 1 by omega with e|e <;> simp [e]
  rw [← first, ← last]
  simp only [score,allocation_bundle,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  by_cases st : t ∈ S
  · have span := (mem t).mp st
    have ne : t ≠ 37 := by omega
    have old : X 0 t = 2 := by unfold X; simp only [Fin.val_zero]; split_ifs <;> omega
    have now : X n t = 1 := by unfold X; split_ifs <;> omega
    have val : table i t = ![0,22,12] i := by
      unfold table
      rw [if_neg (by omega : ¬ t.val < 6),if_neg (by omega : ¬ t.val < 12),
        if_neg (by omega : ¬ t.val < 18),if_neg (by omega : ¬ t.val = 18),
        if_neg (by omega : ¬ t.val < 25),if_pos (by omega : t.val < 31)]
    rw [if_pos st,if_neg ne,old,now,val]
    unfold shiftPay
    ring
  rw [if_neg st]
  by_cases e : t = 37
  · subst t
    have old : X 0 37 = 2 := by rfl
    have val : table i 37 = 10 := by rfl
    have now : X n 37 = if n.val % 2 = 1 then 1 else 2 := by
      unfold X
      rw [show (37 : Fin 38).val = 37 from rfl]
      split_ifs <;> omega
    rw [if_pos rfl,old,now,val]
    by_cases e : n.val % 2 = 1 <;> simp only [e,if_true,if_false,shiftPay] <;> ring
  have same : X n t = X 0 t := by
    rw [mem] at st
    unfold X
    simp only [Fin.val_zero]
    split_ifs <;> first | rfl | omega
  rw [if_neg e,same,add_zero,add_zero]

private lemma xbase :
    score (X 0) 0 0 = -204 ∧ score (X 0) 0 1 = -181 ∧ score (X 0) 0 2 = -5918 ∧
    score (X 0) 1 0 = -6072 ∧ score (X 0) 1 1 = -241 ∧ score (X 0) 1 2 = 10 ∧
    score (X 0) 2 0 = -6132 ∧ score (X 0) 2 1 = -313 ∧ score (X 0) 2 2 = 142 := by
  decide +kernel

lemma xs (n : Fin 14) : score (X n) 0 0 = -204 ∧
    score (X n) 1 1 = target n ∧ score (X n) 2 2 = park n := by
  obtain ⟨a,_,_,_,b,_,_,_,c⟩ := xbase
  rw [shiftScore n 0 0,shiftScore n 1 1,shiftScore n 2 2,a,b,c]
  simp [shiftPay,target,park]; omega

private lemma xoff (n : Fin 14) :
    -181 ≤ score (X n) 0 1 ∧ score (X n) 0 2 ≤ -5918 ∧
    score (X n) 1 0 = -6072 ∧ score (X n) 1 2 ≤ 10 ∧
    score (X n) 2 0 = -6132 ∧ score (X n) 2 1 ≤ -231 := by
  obtain ⟨_,a,b,c,_,d,e,f,_⟩ := xbase
  rw [shiftScore n 0 1,shiftScore n 0 2,shiftScore n 1 0,shiftScore n 1 2,
    shiftScore n 2 0,shiftScore n 2 1,a,b,c,d,e,f]
  simp [shiftPay]; omega

private lemma scoreFail (A : Assignment 38) (i j : Fin 3)
    (gap : score A i i + 22 < score A i j)
    (atom : ∀ t, (if A t = j then table i t else 0) -
        (if A t = i then table i t else 0) ≤ 22) : fails v A i j := by
  constructor
  · rw [sc,sc,Int.cast_lt]
    omega
  intro t _
  rw [erase_value,erase_value,sc,sc]
  unfold v
  have step : score A i i - (if A t = i then table i t else 0) <
      score A i j - (if A t = j then table i t else 0) := by
    have := atom t
    omega
  split_ifs at step ⊢ <;> exact_mod_cast step

lemma xf (n : Fin 14) : fails v (X n) 0 1 := by
  apply scoreFail
  · have a := (xs n).1
    have b := (xoff n).1
    omega
  intro t
  have atom : ∀ y : Fin 38, table 0 y ≤ 22 ∧
      (y.val < 6 ∨ (12 ≤ y.val ∧ y.val < 18) → -22 ≤ table 0 y) := by
    decide +kernel
  have own : X n t = 0 → t.val < 6 ∨ (12 ≤ t.val ∧ t.val < 18) := by
    unfold X
    split_ifs <;> omega
  obtain ⟨up,low⟩ := atom t
  by_cases e : X n t = 0
  · have bound := low (own e)
    rw [if_neg (by omega : X n t ≠ 1),if_pos e]
    omega
  rw [if_neg e]
  split <;> omega

lemma xu (n : Fin 14) {i j : Fin 3} (f : fails v (X n) i j) : i = 0 ∧ j = 1 := by
  obtain ⟨a,b,c⟩ := xs n
  obtain ⟨_,r,s,t,u,w⟩ := xoff n
  unfold target at b
  unfold park at c
  have no : ¬ fails v (X n) 1 2 := by
    intro bad
    have owner : X n 18 = 1 := by
      unfold X
      rw [show (18 : Fin 38).val = 18 from rfl]
      split_ifs <;> omega
    have mem : (18 : Fin 38) ∈ allocation_bundle (X n) 1 := by
      simp [allocation_bundle,owner]
    have h := bad.2 18 (mem_union_left _ mem)
    rw [erase_value,erase_value,sc,sc,owner,if_pos rfl,if_neg (by decide : (1 : Fin 3) ≠ 2),
      sub_zero] at h
    have lt : score (X n) 1 1 - table 1 18 < score (X n) 1 2 := by
      unfold v at h
      exact_mod_cast h
    rw [show table 1 18 = -313 from rfl] at lt
    omega
  have z := f.1
  rw [sc,sc,Int.cast_lt] at z
  have exclude : ¬ (i = 1 ∧ j = 2) := by rintro ⟨rfl,rfl⟩; exact no f
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl <;>
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl|rfl|rfl <;> omega

lemma ds : score D 0 0 = -253 ∧ score D 1 1 = -204 ∧ score D 2 2 = 214 := by
  decide +kernel

lemma df : fails v D 1 2 := by
  apply scoreFail
  · have h : score D 1 2 = 142 := by decide +kernel
    rw [ds.2.1,h]
    decide
  decide +kernel

lemma noJoint : ¬ ∃ A, ∀ i, 0 ≤ Utility v A i := by
  rintro ⟨A,h⟩
  have w : score A (A 18) (A 18) < 0 := by
    have c := (cap A (A 18)).2 18
    have e : ∀ i, table i 18 = -313 := by decide +kernel
    simp only [cash,if_true,e] at c
    omega
  have z := h (A 18)
  rw [Utility,sc] at z
  exact w.not_ge (by exact_mod_cast z)

lemma effd : efficient v D := by
  rintro ⟨A,h,i,u⟩
  simp only [sc,Int.cast_le,Int.cast_lt] at h u
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have e := ds
  have fl := floors (A:=A) (by omega) (by omega) (by omega)
  have a := project A fl 0 2 (by decide)
  have b := project A fl 1 0 (by decide)
  have c := project A fl 2 1 (by decide)
  have w := iso (net A 0) (net A 1) (net A 2) (A 18) (A 37)
    (netBound A 0) (netBound A 1).1 (netBound A 2).2 (by omega) (by omega) (by omega)
  obtain rfl | rfl | rfl := (show i = 0 ∨ i = 1 ∨ i = 2 by omega) <;> omega

lemma effx (n : Fin 14) : efficient v (X n) := by
  rintro ⟨A,h,i,u⟩
  simp only [sc,Int.cast_le,Int.cast_lt] at h u
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have e := xs n
  have q : ∀ m, lo m < target m := by decide +kernel
  have qq := q n
  have t := tight A n (by omega) (by omega) (by omega)
  obtain rfl | rfl | rfl := (show i = 0 ∨ i = 1 ∨ i = 2 by omega) <;> omega

lemma stop (n : Fin 14) (B : Assignment 38) (x : Utility v (X n) 0 < Utility v B 0)
   (y : Utility v (X n) 2 ≤ Utility v B 2) : Utility v B 1 ≤ (lo n : ℝ) := by
  simp only [Utility,sc,Int.cast_lt,Int.cast_le] at x y ⊢
  have e := xs n
  by_contra! p
  have a := tight B n (by omega) p (by omega)
  omega

lemma out (n : Fin 14) (B : Assignment 38) (g : move v (X n) B) :
    Utility v B 1 ≤ (lo n : ℝ) := by
  obtain ⟨_,i,j,f,h,w⟩ := g
  obtain ⟨rfl,rfl⟩ := xu n f
  exact stop n B h (w 2 (by decide) (by decide))

lemma badX (n : Fin 14) : bad v (X n) := by
  refine ⟨effx n,?_⟩
  unfold fair
  push Not
  exact ⟨0,1,xf n⟩

lemma badD : bad v D := by
  refine ⟨effd,?_⟩
  unfold fair
  push Not
  exact ⟨1,2,df⟩

lemma topD (A : Assignment 38) : Utility v A 2 ≤ Utility v D 2 := by
  rw [Utility,Utility,sc,sc,ds.2.2,Int.cast_le]
  exact (cap A 2).1

lemma floorX (n : Fin 14) : ∀ r, L r ≤ Utility v (X n) r := by
  have b : ∀ m, -253 ≤ target m ∧ -253 ≤ park m := by decide +kernel
  have h := b n
  have e := xs n
  have p := floors (A:=X n) (by omega) (by omega) (by omega)
  intro r
  rw [Utility,sc]
  unfold L
  exact_mod_cast p r

lemma floorD : ∀ r, L r ≤ Utility v D r := by
  have e := ds
  have p := floors (A:=D) (by omega) (by omega) (by omega)
  intro r
  rw [Utility,sc]
  unfold L
  exact_mod_cast p r

lemma eqD : Utility v D 0 = L 0 := by
  rw [Utility,sc,ds.1]
  norm_num [L]

lemma low0 (S : Finset (Assignment 38)) (x : X 0 ∈ S) : low v S L 0 1 2 := by
  refine ⟨X 0,x,effx 0,xf 0,?_,floorX 0,?_⟩
  · rw [Utility,sc,(xs 0).2.1,show target 0 = -241 by decide +kernel]
    norm_num [L]
  intro B p q
  have e := stop 0 B p q
  rw [show lo 0 = -253 by decide +kernel] at e
  simpa [L] using e

end CoverExample
open CoverExample MannaFirst MannaGain MixedManna

theorem mixed_manna_first_band_stops (n : Fin 14) :
    bad CoverExample.v (CoverExample.X n) ∧
    MannaSplit.fails CoverExample.v (CoverExample.X n) 0 1 ∧
    Utility CoverExample.v (CoverExample.X n) 0 = -204 ∧
    Utility CoverExample.v (CoverExample.X n) 1 = (CoverExample.target n : ℝ) ∧
    ∀ B, move CoverExample.v (CoverExample.X n) B →
      Utility CoverExample.v B 1 ≤ (CoverExample.lo n : ℝ) := by
  refine ⟨CoverExample.badX n,CoverExample.xf n,?_,?_,CoverExample.out n⟩
  · rw [Utility,CoverExample.sc,(CoverExample.xs n).1]
    norm_num
  rw [Utility,CoverExample.sc,(CoverExample.xs n).2.1]
