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
# mixed_manna_strong_price_obstruction

Topic: fair_division   Node: b0283b4dc9bd

Provenance: original. Related work: OP-13, arXiv:1807.10684. Stronger comparison test in experiments 84291–84295.

There exist a real additive profile w for three agents on six items and four assignments A indexed by two bits, with the following properties all holding for the same w,A. For a profile of three real additive utility rows, use four complete assignments indexed by bits a,b. Item g goes to agent 0 if a=1 and otherwise to 2. A distinct c goes to agent 1 if b=1 and otherwise to 2. All other owners stay fixed. Each item goes to a maximizing agent at all four assignments and has weakly common signs across the three agents, all nonnegative or all nonpositive. Write i to j for strict envy by i toward j persisting after every single deletion from their two bundles. Require a failure 0 to 1 in 00, one toward 2 in 01, one from 2 in 10, and one of these three cases. In 11 there is a failure 1 to 0, or there are failures 1 to 2 in 11 and 2 to 0 in 10, or there are failures 2 to 0 in 11 and 1 to 2 in 01. Take g to be item 0 and c to be item 1. Agent 2 strictly likes g and strictly dislikes c. The profile and the four assignments admit a rescue, meaning that there exists a complete EF1 Pareto-efficient assignment giving agents 0,1,2 at least their respective utilities in 00,11,10. Additionally, for every complete Pareto-efficient assignment X there are distinct agents i and j such that i's value for its own bundle is strictly below the sum of the prices of j's bundle, both before and after deleting any one item from the union of those two bundles. An item's price equals its value to its owner at 00.
-/

namespace MannaStrongPrice
open Finset MixedManna MannaSplit MannaCycle

abbrev I := Fin 3
abbrev G := Fin 6
abbrev Alloc := G → I

def u : I → G → ℤ :=
  ![![100,-200,1,1,1,1], ![50,-60,10,10,10,10], ![100,-60,0,0,0,0]]

def a : MannaWindow.Corners 6 := fun r s =>
  ![if r then 0 else 2, if s then 1 else 2, 1, 1, 1, 1]

noncomputable def v (i : I) (x : G) : ℝ := u i x
def e : Alloc := ![2,2,0,0,1,1]
def z (X : Alloc) (i : I) : ℤ := ∑ x ∈ allocation_bundle X i, u i x
def p (x : G) : ℤ := u (a false false x) x

def gap (X : Alloc) (i j : I) (price : G → ℤ) : Prop :=
  z X i < ∑ x ∈ allocation_bundle X j, price x ∧
    ∀ x ∈ allocation_bundle X i ∪ allocation_bundle X j,
      (∑ y ∈ (allocation_bundle X i).erase x, u i y) <
       ∑ y ∈ (allocation_bundle X j).erase x, price y

def better (X Y : Alloc) : Prop :=
  (∀ i, z X i ≤ z Y i) ∧ ∃ i, z X i < z Y i

-- Moving the pair together to 2 helps either leaf that owns it.
-- Each small good at 2 can go to 1 without costing 2 anything.
def restore (X : Alloc) : Alloc := fun x =>
  if x < 2 then 2 else if X x = 0 then 0 else 1

-- With split ownership compare the chore holder to the good holder.
-- With both at 2 the two leaves demand incompatible numbers of small goods.
def block (X : Alloc) : Prop := ¬ better e X ∧
  (better X (restore X) ∨
    (X 1 ≠ X 0 ∧ gap X (X 1) (X 0) p) ∨ gap X 0 1 p ∨ gap X 1 0 p)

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

theorem vf (X : Alloc) (i j : I) : gap X i j (u i) ↔ fails v X i j := by
  simp only [gap,z,fails,value,v,← Int.cast_sum,Int.cast_lt]

theorem signs : same v := by
  refine ⟨fun x => decide (x ≠ 1),?_⟩
  have sign : ∀ i x, if decide (x ≠ 1) then 0 ≤ u i x else u i x ≤ 0 := by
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

theorem feasible : MannaWindow.rescue v a := by
  refine ⟨e,?_,?_,?_⟩
  · have ok : ∀ i j, ¬ gap e i j (u i) := by unfold gap; decide +kernel
    intro i j
    by_contra! h
    exact ok i j ((vf e i j).mpr h)
  · rintro ⟨Y,hY⟩
    apply (allCheck Y).1
    simpa only [better,castZ,Int.cast_le,Int.cast_lt] using hY
  · simp only [castZ,Int.cast_le]
    decide +kernel

theorem obstruction (X : Alloc) (hp : efficient v X) :
    ∃ i j : I, i ≠ j ∧
      value v X i i < ∑ x ∈ allocation_bundle X j, v (a false false x) x ∧
      ∀ x ∈ allocation_bundle X i ∪ allocation_bundle X j,
        (∑ y ∈ (allocation_bundle X i).erase x, v i y) <
         ∑ y ∈ (allocation_bundle X j).erase x, v (a false false y) y := by
  have witness : ∃ i j : I, i ≠ j ∧ gap X i j p := by
    rcases (allCheck X).2 with d | h | h | h
    · exfalso
      apply hp
      refine ⟨restore X,?_⟩
      simpa only [better,castZ,Int.cast_le,Int.cast_lt] using d
    · exact ⟨X 1,X 0,h⟩
    · exact ⟨0,1,by decide,h⟩
    · exact ⟨1,0,by decide,h⟩
  simpa only [gap,z,p,value,v,← Int.cast_sum,Int.cast_lt] using witness

end MannaStrongPrice

theorem mixed_manna_strong_price_obstruction :
    ∃ (w : Fin 3 → Fin 6 → ℝ) (A : MannaWindow.Corners 6),
      MannaCycle.same w ∧ MannaWindow.cell w 0 1 A ∧ 0 < w 2 0 ∧ w 2 1 < 0 ∧
      MannaWindow.pattern w A ∧ MannaWindow.rescue w A ∧
      ∀ X : Fin 6 → Fin 3, MixedManna.efficient w X →
        ∃ i j : Fin 3, i ≠ j ∧
          MixedManna.value w X i i < ∑ x ∈ allocation_bundle X j, w (A false false x) x ∧
          ∀ x ∈ allocation_bundle X i ∪ allocation_bundle X j,
            (∑ y ∈ (allocation_bundle X i).erase x, w i y) <
             ∑ y ∈ (allocation_bundle X j).erase x, w (A false false y) y := by
  exact ⟨MannaStrongPrice.v, MannaStrongPrice.a, MannaStrongPrice.signs,
    MannaStrongPrice.square, MannaStrongPrice.prices.1, MannaStrongPrice.prices.2,
    MannaStrongPrice.arrows, MannaStrongPrice.feasible, MannaStrongPrice.obstruction⟩
