import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanRoundedImportCondition
import AFTD.Kb.Tcs.RecamanLogarithmicFullImportIffAllDonors
import AFTD.Kb.Tcs.RecamanFullFloorImportTestImpliesWitnessDescent
import AFTD.Kb.Tcs.RecamanAscendingBridgeTestIffWitnessDescent
import AFTD.Kb.Tcs.RecamanProgramAllSuffixWitnesses
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanSharpBlockLanguageScore
import AFTD.Kb.Tcs.RecamanPermanentAscentFloorReadingSpacing
import AFTD.Kb.Tcs.RecamanArbitrarySharpBlockConcatenation
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.M

/-!
# recaman_rounded_import_condition_implies_witness_descent

Topic: combinatorics   Node: f5afef5629de

Provenance: original. Related work: OP-2872, arXiv:2612.03291 §7. Integer rounding of the full import price at a permanent ascent.

Assume recaman_rounded_import_condition, the single rounded full import test on every irreducible ascending bridge. Then for every natural N and every length N walk u with integer heights and steps of plus or minus one, starting at any height, the number of rise positions having at least one earlier signed-area witness is at most the number of descent positions, counting each position once.
-/

namespace RecamanBridgeComposition
open RecamanProgram RecamanSharp RecamanWordInterface RecamanFullImports

theorem finish_at (w : List Bool) : atHeight w w.length=finish w := by simp [atHeight,finish]
theorem finish_append (w z : List Bool) : finish (w++z)=finish w+finish z := congrArg Prod.fst (append w z)
theorem nat_finite_ceiling (w : List Bool) (cap : ceiling w) : ∀ i, path w i≤path w (Fin.last w.length) := by
  intro i
  change atHeight w i.val≤atHeight w w.length
  rw [finish_at]
  exact cap i.val (by have :=i.isLt;omega)

theorem top_agrees (w : List Bool) : (roofDown w).card=topDown w := by
  classical
  change ((finite_walk_down_steps (path w)).filter (fun t => path w t.castSucc=atHeight w w.length)).card=_
  rw [finish_at]
  unfold finite_walk_down_steps topDown departures
  rw [Finset.filter_filter,Finset.card_filter,Finset.card_filter,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro t _
  have rel : (path w t.succ=path w t.castSucc-1 ∧ path w t.castSucc=finish w) ↔
      (w[t.val]?.getD false=false ∧ atHeight w t.val=finish w) := and_congr (step_direction w t).2 Iff.rfl
  by_cases ok : path w t.succ=path w t.castSucc-1 ∧ path w t.castSucc=finish w
  · rw [if_pos ok,if_pos (rel.mp ok)]
  · rw [if_neg ok,if_neg (fun h => ok (rel.mpr h))]

theorem at_join (a b : List Bool) (i : Nat) : atHeight (a++b) (a.length+i)=finish a+atHeight b i := by
  unfold atHeight finish;rw [List.take_length_add_append,append]
theorem at_left (a b : List Bool) (i : Nat) (hi : i≤a.length) : atHeight (a++b) i=atHeight a i := by
  simp only [atHeight,List.take_append_of_le_length hi]

theorem dep_join (a b : List Bool) (h : Int) :
    (departures (a++b) false h).card=(departures a false h).card+(departures b false (h-finish a)).card := by
  simp only [departures,Finset.card_filter,List.length_append,Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have il:=Finset.mem_range.mp hi
    simp only [List.getElem?_append_left il,at_left _ _ _ il.le]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [List.getElem?_append_right (Nat.le_add_right a.length i),Nat.add_sub_cancel_left,at_join]
    split_ifs <;> simp_all <;> omega

theorem cap_join (a b : List Bool) (pa : ceiling a) (pb : ceiling b) (high : 0≤finish b) : ceiling (a++b) := by
  intro i il
  rw [finish_append]
  by_cases small : i≤a.length
  · rw [at_left _ _ _ small];have :=pa i small;omega
  let j:=i-a.length
  have eq : i=a.length+j := by dsimp [j];omega
  have jl : j≤b.length := by rw [List.length_append] at il;omega
  rw [eq,at_join];have :=pb j jl;omega

theorem top_join (a b : List Bool) (bottom : ceiling a) (above : 0 < finish b) : topDown (a++b)=topDown b := by
  unfold topDown
  rw [finish_append,dep_join]
  have none : departures a false (finish a+finish b)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨rng,_,h⟩:=Finset.mem_filter.mp hi
    have :=bottom i (Finset.mem_range.mp rng).le
    omega
  rw [none];simp

theorem joined_roof (a b : List Bool) (ac : ceiling a) (bc : bounded b) :
    topDown ((a++[true])++b)=topDown b := by
  unfold topDown
  rw [finish_append,finish_append,dep_join,dep_join]
  have one : finish [true]=1 := rfl
  have nn : 0≤finish b := by simpa only [finish_at] using (bc b.length (le_refl _)).1
  have none : departures a false (finish a+finish [true]+finish b)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨rng,_,h⟩:=Finset.mem_filter.mp hi
    have :=ac i (Finset.mem_range.mp rng).le
    omega
  have noDown (h : Int) : departures [true] false h=∅ := by
    ext i
    simp only [departures,Finset.mem_filter,Finset.mem_range,Finset.notMem_empty,iff_false,List.length_singleton]
    rintro ⟨lt,im,_⟩
    have eq : i=0 := by omega
    subst i;contradiction
  rw [none,noDown,finish_append];simp

theorem capped_rise : ceiling [true] := by intro i h;change i≤1 at h;interval_cases i <;> decide
open RecamanFullReceiver
theorem pad_pos (w : List Bool) (nn : ∀ i≤w.length, 0≤atHeight w i) :
    ∀ i≤(w++[true]).length, 0≤atHeight (w++[true]) i := by
  intro i il
  by_cases small : i≤w.length
  · rw [at_left _ _ _ small];exact nn i small
  · have endAt : i=(w++[true]).length := by simp only [List.length_append,List.length_singleton] at il ⊢;omega
    rw [endAt,finish_at,finish_append]
    have high:=nn w.length (le_refl _)
    rw [finish_at] at high
    change 0≤finish w+1
    omega


def integerLaw (b : List Bool) : Prop := ∀ x : List Bool, ceiling x →
    Nat.log 2 (topDown b+1)+score (x++[true]) (b++[true])≤Nat.log 2 (topDown x+1)+b.count false

theorem int_join {a b : List Bool} (ab : bounded a) (bb : bounded b)
    (la : integerLaw a) (lb : integerLaw b) : integerLaw ((a++[true])++b) := by
  intro x xc
  let p:=(x++[true])++a
  have ac : ceiling a := fun i hi => (ab i hi).2
  have ap : 0≤finish a := by simpa only [finish_at] using (ab a.length (le_refl _)).1
  have pc : ceiling p := cap_join _ _ (cap_join _ _ xc capped_rise (by decide)) ac ap
  have first:=la x xc
  have second:=lb p pc
  have roofP : topDown p=topDown a := joined_roof x a xc ab
  rw [roofP] at second
  have scoreEq : score (x++[true]) (((a++[true])++b)++[true]) =
      score (x++[true]) (a++[true])+score (p++[true]) (b++[true]) := by
    rw [List.append_assoc (a++[true]),score_append]
    simp only [p,List.append_assoc]
  rw [joined_roof _ _ ac bb,scoreEq,List.count_append,List.count_append]
  rw [show [true].count false=0 by decide]
  omega

theorem all_int (test : ∀ w : List Bool, bounded w → irreducible w → fullLog w)
    (w : List Bool) (bd : bounded w) : integerLaw w := by
  classical
  generalize len : w.length=n
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    have short (z : List Bool) (lt : z.length<w.length) (bz : bounded z) : integerLaw z :=
      ih _ (by omega) z bz rfl
    by_cases irr : irreducible w
    · have pos:=pad_pos w (fun i hi => (bd i hi).1)
      have hww:= (bd w.length (le_refl _)).1
      have high : 0<atHeight (w++[true]) (w++[true]).length := by
        rw [finish_at,finish_append];rw [finish_at] at hww;change 0<finish w+1;omega
      obtain ⟨l,lp,lr,iff⟩:=RecamanIntegerBudget.logarithmic (w++[true]) pos high
      intro x cap
      have h:=(iff _ _).mpr (test w bd irr l lp lr) x (nat_finite_ceiling _ cap)
      rwa [top_agrees] at h
    · unfold irreducible at irr
      obtain ⟨a,b,eq,ab,bb⟩:=Classical.not_not.mp irr
      subst w
      exact int_join ab bb (short a (by simp) ab) (short b (by simp only [List.length_append,List.length_singleton];omega) bb)

theorem int_test (test : ∀ w : List Bool, bounded w → irreducible w → fullLog w) :
    ∀ (N : Nat) (u : Fin (N+1) → Int), finite_walk N u →
      (finite_walk_witnessed_up_steps u).card≤(finite_walk_down_steps u).card := by
  apply recaman_ascending_bridge_test_iff_witness_descent.mpr
  intro H M u walk start finishU bounds
  obtain ⟨w,eq,all⟩:=encode u walk start
  subst M
  have pathEq : path w=u := funext all
  have bound : bounded w := by
    intro i il
    have f:=all (Fin.last w.length)
    change atHeight w w.length=u (Fin.last w.length) at f
    rw [finish_at,finishU] at f
    have p:=bounds ⟨i,by omega⟩
    have eq:=all ⟨i,by omega⟩
    change atHeight w i=_ at eq
    omega
  have nw : ceiling ([] : List Bool) := by
    intro i h
    have e : i=0 := by simpa using h
    rw [e];rfl
  have empty:=all_int test w bound [] nw
  have nilstock : positiveStock []=∅ := by decide
  have nr : Nat.log 2 (topDown []+1)=0 := by decide
  rw [true_count _ _ (nonnegative_suffix _ (nat_finite_ceiling _ nw))
    (pad_pos w (fun i hi => (bound i hi).1)),nilstock,nr,score_append] at empty
  rw [←pathEq,score_card,down_card]
  omega
end RecamanBridgeComposition

theorem recaman_rounded_import_condition_implies_witness_descent (test : recaman_rounded_import_condition)
    (N : Nat) (u : Fin (N+1) → Int) (walk : finite_walk N u) :
    (finite_walk_witnessed_up_steps u).card ≤ (finite_walk_down_steps u).card := by
  exact RecamanBridgeComposition.int_test test N u walk
