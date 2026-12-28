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
# mixed_manna_four_directions

Topic: fair_division   Node: 093ed6ba3c1a

Provenance: original. Related work: OP-13, arXiv:1807.10684. Experiments 84493 and 84505, 84507, 84510–84512, maximizing the number of protected comparisons.

For a profile of three real additive utility rows, use four complete assignments indexed by bits a,b. Item g goes to agent 0 if a=1 and otherwise to 2. A distinct c goes to agent 1 if b=1 and otherwise to 2. All other owners stay fixed. Each item goes to a maximizing agent at all four assignments and has weakly common signs across the three agents, all nonnegative or all nonpositive. Write i to j for strict envy by i toward j persisting after every single deletion from their two bundles. Require a failure 0 to 1 in 00, one toward 2 in 01, one from 2 in 10, and one of these three cases. In 11 there is a failure 1 to 0, or there are failures 1 to 2 in 11 and 2 to 0 in 10, or there are failures 2 to 0 in 11 and 1 to 2 in 01. The floors for agents 0, 1 and 2 are their own utilities at 00, 11 and 10 respectively. There exists such a profile with six items, g item 0 and c item 1, worth strictly positive and strictly negative values respectively to agent 2. For each ordered pair of distinct agents i,j the maximum own utility of i in a failure i to j among assignments meeting all floors is an integer and is attained at a Pareto-efficient assignment. Count how many of these six maxima an assignment beats strictly in the corresponding source coordinate. Among assignments meeting all floors a Pareto-efficient one beats four. An EF1 Pareto-efficient one beats three, and every EF1 Pareto-efficient one beats at most three.
-/

namespace MannaFour
open Finset MixedManna MannaSplit MannaCycle

abbrev I := Fin 3
abbrev G := Fin 6
abbrev Alloc := G → I

def u : I → G → ℤ :=
  ![![556,-673,6,-583,123,-205],![504,-673,39,-175,143,-298],![556,-673,62,-173,106,-326]]

def a : MannaWindow.Corners 6 := fun r s =>
  ![if r then 0 else 2,if s then 1 else 2,2,2,1,0]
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



def e : Alloc := ![2,1,2,2,1,2]
def attacks : I → I → Alloc :=
  ![![e,![2,2,1,2,1,2],![1,1,0,1,2,0]],
    ![![2,2,0,2,0,2],e,![0,0,2,1,0,0]],
    ![![1,1,2,2,0,1],![0,0,1,2,0,0],e]]
def t : I → I → ℤ := ![![0,0,-199],![0,0,-175],![-111,-173,0]]

def count (X : Alloc) : ℕ :=
  (if t 0 1 < fast X 0 then 1 else 0) + (if t 0 2 < fast X 0 then 1 else 0) +
  (if t 1 0 < fast X 1 then 1 else 0) + (if t 1 2 < fast X 1 then 1 else 0) +
  (if t 2 0 < fast X 2 then 1 else 0) + (if t 2 1 < fast X 2 then 1 else 0)

def block (X : Alloc) : Prop :=
  (∀ i j, ¬ better (attacks i j) X) ∧ (¬ better (a true false) X) ∧
  (-205 ≤ fast X 0 → -530 ≤ fast X 1 → -784 ≤ fast X 2 →
    (∀ i j, i ≠ j → t i j < fast X i → ¬ gap X i j) ∧
    (count X ≤ 3 ∨ gap X 2 0 ∨ gap X 2 1 ∨ gap X 1 0 ∨ gap X 1 2 ∨
      gap X 0 1 ∨ gap X 0 2 ∨ better X ![0,0,2,1,0,1] ∨
      better X ![0,0,1,2,0,2] ∨ better X ![0,0,1,1,0,1]))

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
  refine ⟨fun x => decide (x = 0 ∨ x = 2 ∨ x = 4),?_⟩
  have sign : ∀ i x, if decide (x = 0 ∨ x = 2 ∨ x = 4) then 0 ≤ u i x else u i x ≤ 0 := by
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
  refine ⟨?_, Or.inr ?_, Or.inl ?_, Or.inl ?_⟩ <;>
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



def window (w : I → G → ℝ) (A : MannaWindow.Corners 6) (X : Alloc) :=
  value w (A false false) 0 0 ≤ value w X 0 0 ∧
  value w (A true true) 1 1 ≤ value w X 1 1 ∧ value w (A true false) 2 2 ≤ value w X 2 2

noncomputable def wins (w : I → G → ℝ) (T : I → I → ℤ) (X : Alloc) : ℕ :=
  (if (T 0 1 : ℝ) < value w X 0 0 then 1 else 0) + (if (T 0 2 : ℝ) < value w X 0 0 then 1 else 0) +
  (if (T 1 0 : ℝ) < value w X 1 1 then 1 else 0) + (if (T 1 2 : ℝ) < value w X 1 1 then 1 else 0) +
  (if (T 2 0 : ℝ) < value w X 2 2 then 1 else 0) + (if (T 2 1 : ℝ) < value w X 2 2 then 1 else 0)

theorem wins_eq (X : Alloc) : wins v t X = count X := by
  simp only [wins,count,quick,castZ,Int.cast_lt]

theorem convertBox (X : Alloc) (h : window v a X) :
    -205 ≤ fast X 0 ∧ -530 ≤ fast X 1 ∧ -784 ≤ fast X 2 := by
  simp only [window,castZ,Int.cast_le] at h
  simp only [quick]
  exact h

theorem upto (X : Alloc) (h : window v a X) (i j : I) (ne : i ≠ j) (f : fails v X i j) :
    value v X i i ≤ (t i j : ℝ) := by
  obtain ⟨x,y,z'⟩ := convertBox X h
  simp only [castZ,Int.cast_le,← quick]
  exact le_of_not_gt fun c => ((allCheck X).2.2 x y z').1 i j ne c ((vf X i j).mpr f)

theorem small (X : Alloc) (h : window v a X) (p : efficient v X) (f : fair v X) :
    wins v t X ≤ 3 := by
  obtain ⟨x,y,z'⟩ := convertBox X h
  rw [wins_eq]
  simpa only [nogap _ f,nd _ p,or_false] using ((allCheck X).2.2 x y z').2

end MannaFour

open MannaFour MixedManna

theorem mixed_manna_four_directions :
    ∃ (w : Fin 3 → Fin 6 → ℝ) (A : MannaWindow.Corners 6) (T : Fin 3 → Fin 3 → ℤ),
      MannaCycle.same w ∧ MannaWindow.cell w 0 1 A ∧ 0 < w 2 0 ∧ w 2 1 < 0 ∧
      MannaWindow.pattern w A ∧
      (∀ i j, i ≠ j → ∃ X, MannaFour.window w A X ∧ MixedManna.efficient w X ∧
        MannaSplit.fails w X i j ∧ MixedManna.value w X i i = (T i j : ℝ)) ∧
      (∀ X, MannaFour.window w A X → ∀ i j, i ≠ j → MannaSplit.fails w X i j →
        MixedManna.value w X i i ≤ (T i j : ℝ)) ∧
      (∃ X, MannaFour.window w A X ∧ MixedManna.efficient w X ∧ MannaFour.wins w T X = 4) ∧
      (∃ X, MannaFour.window w A X ∧ MixedManna.efficient w X ∧ MixedManna.fair w X ∧
        MannaFour.wins w T X = 3) ∧
      ∀ X, MannaFour.window w A X → MixedManna.efficient w X → MixedManna.fair w X →
        MannaFour.wins w T X ≤ 3 := by
  refine ⟨v,a,t,signs,square,prices.1,prices.2,arrows,?_,upto,?_,?_,small⟩
  · have b : ∀ i j, i ≠ j → inBox (attacks i j) ∧ gap (attacks i j) i j ∧
        z (attacks i j) i = t i j := by
      unfold inBox gap
      decide +kernel
    intro i j n
    obtain ⟨c,f,g⟩ := b i j n
    refine ⟨attacks i j,?_,po _ (fun X => (allCheck X).1 i j),(vf _ _ _).mp f,?_⟩
    · simpa only [window,inBox,castZ,Int.cast_le] using c
    simpa only [castZ,Int.cast_inj] using g
  · refine ⟨a true false,?_,po _ (fun X => (allCheck X).2.1),?_⟩
    · simp only [window,castZ,Int.cast_le]
      decide +kernel
    rw [wins_eq]
    decide +kernel
  refine ⟨e,?_,po _ (fun X => (allCheck X).1 0 0),free _ ?_,?_⟩
  · simp only [window,castZ,Int.cast_le]
    decide +kernel
  · unfold gap
    decide +kernel
  rw [wins_eq]
  decide +kernel
