import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceSquare
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary

/-!
# mixed_manna_payer_guard_obstruction

Topic: fair_division   Node: 803bc9055eaf

Provenance: original. Related work: OP-13, arXiv:1807.10684. Experiments 84430, 84431, 84442–84444. Test using only efficient witnesses for the two moving payments.

Existentially quantify a three-agent real profile and four complete assignments on six items indexed by two Boolean bits, satisfying all of the following conditions together. For a profile of three real additive utility rows, use four complete assignments indexed by bits a,b. Item g goes to agent 0 if a=1 and otherwise to 2. A distinct c goes to agent 1 if b=1 and otherwise to 2. All other owners stay fixed. Each item goes to a maximizing agent at all four assignments and has weakly common signs across the three agents, all nonnegative or all nonpositive. Write i to j for strict envy by i toward j persisting after every single deletion from their two bundles. Require a failure 0 to 1 in 00, one toward 2 in 01, one from 2 in 10, and one of these three cases. In 11 there is a failure 1 to 0, or there are failures 1 to 2 in 11 and 2 to 0 in 10, or there are failures 2 to 0 in 11 and 1 to 2 in 01. The floors for agents 0, 1 and 2 are their own utilities at 00, 11 and 10 respectively. There exists such a profile with six items, g item 0 and c item 1, worth strictly positive and strictly negative values respectively to agent 2. A complete EF1 Pareto-efficient assignment meeting all floors exists. There are Pareto-efficient assignments L and R meeting the floors with failures 1 to 2 at L and 2 to 1 at R. Every Pareto-efficient assignment meeting the floor for agent 0, giving 1 strictly more than its own utility at L and giving 2 strictly more than its own utility at R has a failure 0 to 1 or 0 to 2.
-/

namespace MannaPayerGuard
open Finset MixedManna MannaSplit MannaCycle

abbrev I := Fin 3
abbrev G := Fin 6
abbrev Alloc := G → I

def u : I → G → ℤ :=
  ![![125,-124,-25,5,-7,-2],![124,-123,-25,5,-47,-12],![125,-123,-224,3,-28,-2]]

def a : MannaWindow.Corners 6 := fun r s =>
  ![if r then 0 else 2,if s then 1 else 2,0,1,0,2]
noncomputable def v (i : I) (x : G) : ℝ := u i x
def z (X : Alloc) (i : I) : ℤ := ∑ x ∈ allocation_bundle X i, u i x
def fast (X : Alloc) (i : I) : ℤ :=
  (if X 0 = i then u i 0 else 0) +
  (if X 1 = i then u i 1 else 0) +
  (if X 2 = i then u i 2 else 0) +
  (if X 3 = i then u i 3 else 0) +
  (if X 4 = i then u i 4 else 0) +
  (if X 5 = i then u i 5 else 0)

theorem quick (X : Alloc) (i : I) : fast X i = z X i := by
  simp [z,allocation_bundle,Finset.sum_filter,Fin.sum_univ_succ,fast,add_assoc]
def gap (X : Alloc) (i j : I) : Prop :=
  z X i < ∑ x ∈ allocation_bundle X j, u i x ∧
    ∀ x ∈ allocation_bundle X i ∪ allocation_bundle X j,
      (∑ y ∈ (allocation_bundle X i).erase x, u i y) <
       ∑ y ∈ (allocation_bundle X j).erase x, u i y
def better (X Y : Alloc) : Prop :=
  (∀ i, fast X i ≤ fast Y i) ∧ ∃ i, fast X i < fast Y i

def inBox (X : Alloc) : Prop :=
  z (a false false) 0 ≤ z X 0 ∧ z (a true true) 1 ≤ z X 1 ∧ z (a true false) 2 ≤ z X 2


def e : Alloc := ![1,2,1,1,0,0]
def l : Alloc := ![0,0,0,2,0,1]
def r : Alloc := ![0,0,0,1,0,2]

def block (X : Alloc) : Prop :=
  (¬ better e X) ∧ (¬ better l X) ∧ (¬ better r X) ∧
  (-32 ≤ fast X 0 → -12 < fast X 1 → -2 < fast X 2 →
    gap X 0 1 ∨ gap X 0 2 ∨ better X ![2,2,0,0,0,2] ∨
    better X ![1,1,0,0,0,0] ∨ better X ![2,2,0,0,0,0])

set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 2700
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000

theorem check : ∀ i j k l m n : I, block ![i,j,k,l,m,n] := by
  unfold block better gap
  decide +kernel

theorem allCheck (X : Alloc) : block X := by
  have eq : ![X 0,X 1,X 2,X 3,X 4,X 5] = X := by funext i; fin_cases i <;> rfl
  rw [← eq]
  exact check _ _ _ _ _ _

theorem castZ (X : Alloc) (i : I) : value v X i i = (z X i : ℝ) := by
  simp only [v,value,z,Int.cast_sum]

theorem vf (X : Alloc) (i j : I) : gap X i j ↔ fails v X i j := by
  simp only [gap,z,fails,value,v,← Int.cast_sum,Int.cast_lt]

theorem signs : same v := by
  refine ⟨fun x => decide (x = 0 ∨ x = 3),?_⟩
  have sign : ∀ i x, if decide (x = 0 ∨ x = 3) then 0 ≤ u i x else u i x ≤ 0 := by
    decide +kernel
  intro i x
  have t := sign i x
  unfold v
  split <;> rename_i h <;> simp only [h,if_true] at t <;> exact_mod_cast t

theorem square : MannaWindow.cell v 0 1 a := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  simp only [v,Int.cast_le]
  decide +kernel

theorem arrows : MannaWindow.pattern v a := by
  refine ⟨?_, Or.inl ?_, Or.inr ?_, Or.inl ?_⟩ <;>
    simp only [← vf] <;> unfold gap <;> decide +kernel

theorem prices : 0 < v 2 0 ∧ v 2 1 < 0 := by
  simp only [v]
  norm_cast


theorem po (X : Alloc) (h : ∀ Y, ¬ better X Y) : efficient v X := by
  rintro ⟨Y,hy⟩
  apply h Y
  simpa only [better,quick,castZ,Int.cast_le,Int.cast_lt] using hy

theorem free (X : Alloc) (h : ∀ i j, ¬ gap X i j) : fair v X := by
  intro i j
  by_contra! f
  exact h i j ((vf X i j).mpr f)

theorem nogap (X : Alloc) (h : fair v X) (i j : I) : ¬ gap X i j := by
  intro f
  have b := (vf X i j).mp f
  rcases h i j with p|⟨x,hx,p⟩
  · exact b.1.not_ge p
  exact (b.2 x hx).not_ge p

theorem nd (X : Alloc) (h : efficient v X) (Y : Alloc) : ¬ better X Y := by
  intro t
  apply h
  refine ⟨Y,?_⟩
  simpa only [better,quick,castZ,Int.cast_le,Int.cast_lt] using t


theorem rescue : MannaWindow.rescue v a := by
  refine ⟨e,free _ ?_,po _ (fun X => (allCheck X).1),?_⟩
  · unfold gap
    decide +kernel
  simp only [castZ,Int.cast_le]
  decide +kernel

theorem obstruct (X : Alloc) (h : efficient v X) (x : value v (a false false) 0 0 ≤ value v X 0 0)
    (y : value v l 1 1 < value v X 1 1) (z' : value v r 2 2 < value v X 2 2) :
    fails v X 0 1 ∨ fails v X 0 2 := by
  have g := (allCheck X).2.2.2
  simp only [nd X h,or_false,quick] at g
  simp only [castZ,Int.cast_le,Int.cast_lt] at x y z'
  rw [show z (a false false) 0 = -32 by decide] at x
  rw [show z l 1 = -12 by decide] at y
  rw [show z r 2 = -2 by decide] at z'
  simpa only [← vf] using g x y z'

end MannaPayerGuard
open MannaPayerGuard MixedManna

theorem mixed_manna_payer_guard_obstruction :
    ∃ (w : Fin 3 → Fin 6 → ℝ) (A : MannaWindow.Corners 6) (L R : Fin 6 → Fin 3),
      MannaCycle.same w ∧ MannaWindow.cell w 0 1 A ∧ 0 < w 2 0 ∧ w 2 1 < 0 ∧
      MannaWindow.pattern w A ∧ (∃ B, MixedManna.fair w B ∧ MixedManna.efficient w B ∧
        MixedManna.value w (A false false) 0 0 ≤ MixedManna.value w B 0 0 ∧
        MixedManna.value w (A true true) 1 1 ≤ MixedManna.value w B 1 1 ∧
        MixedManna.value w (A true false) 2 2 ≤ MixedManna.value w B 2 2) ∧
      MixedManna.efficient w L ∧ MixedManna.efficient w R ∧
      MannaSplit.fails w L 1 2 ∧ MannaSplit.fails w R 2 1 ∧
      (∀ Y, Y = L ∨ Y = R →
        MixedManna.value w (A false false) 0 0 ≤ MixedManna.value w Y 0 0 ∧
        MixedManna.value w (A true true) 1 1 ≤ MixedManna.value w Y 1 1 ∧
        MixedManna.value w (A true false) 2 2 ≤ MixedManna.value w Y 2 2) ∧
      ∀ X, MixedManna.efficient w X →
        MixedManna.value w (A false false) 0 0 ≤ MixedManna.value w X 0 0 →
        MixedManna.value w L 1 1 < MixedManna.value w X 1 1 →
        MixedManna.value w R 2 2 < MixedManna.value w X 2 2 →
        MannaSplit.fails w X 0 1 ∨ MannaSplit.fails w X 0 2 := by
  refine ⟨v,a,l,r,signs,square,prices.1,prices.2,arrows,rescue,
    po _ (fun X => (allCheck X).2.1),po _ (fun X => (allCheck X).2.2.1),?_,?_,?_,obstruct⟩
  · rw [← vf]
    unfold gap
    decide +kernel
  · rw [← vf]
    unfold gap
    decide +kernel
  rintro Y (rfl|rfl) <;> simp only [castZ,Int.cast_le] <;> decide +kernel
