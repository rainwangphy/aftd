import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceSquare
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary

/-!
# mixed_manna_price_two_payers

Topic: fair_division   Node: 8cf7b62309ce

Provenance: original. Related work: OP-13, arXiv:1807.10684. Limitation of the one-payer strengthening of mixed_manna_price_window. Search 83787, verified and compressed in 83795, 83796, 83797.

There exist a table w of three real additive utility rows on six items and four complete assignments A indexed by two bits a,b with all the following properties simultaneously. Each item has three nonnegative or three nonpositive values. Every assignment in A gives each item to a maximizing agent. Item 0 goes to agent 0 if a=1 and to 2 otherwise, item 1 goes to agent 1 if b=1 and to 2 otherwise. All remaining owners are fixed. A failure means strict envy before and after every single deletion in the two compared bundles. In 00 there is a failure from 0 to 1, in 01 one toward 2, in 10 one from 2. In addition, in 11 there is a failure from 1 to 0, or 11 has 1 to 2 and 10 has 2 to 0, or 11 has 2 to 0 and 01 has 1 to 2. Agent 2 values items 0 and 1 at 83 and −118 respectively. Own utilities in 00 are (−35,43,−69). Some complete EF1 Pareto-efficient assignment strictly beats (−35,−40,−152) in all coordinates. Every complete EF1 Pareto-efficient assignment strictly beating that triple has utility strictly below 43 for agent 1 and strictly below −69 for agent 2. Pareto efficiency refers to integral assignments.
-/

namespace MannaTwoLosses
open Finset MixedManna MannaSplit MannaCycle
abbrev I := Fin 3
abbrev G := Fin 6
abbrev Alloc := G → I
def u : I → G → ℤ :=
  ![![83,-118,-35,35,-35,-35],![83,-118,-38,43,-18,-21],![83,-118,-35,15,-16,-18]]
def a : MannaWindow.Corners 6 := fun r s =>
  ![if r then 0 else 2,if s then 1 else 2,0,1,2,2]
def e : Alloc := ![2,2,2,1,1,2]
def z (A : Alloc) (i : I) : ℤ := ∑ x ∈ allocation_bundle A i, u i x
def bad (A : Alloc) (i j : I) : Prop :=
  z A i < ∑ x ∈ allocation_bundle A j, u i x ∧
    ∀ x ∈ allocation_bundle A i ∪ allocation_bundle A j,
      (∑ y ∈ (allocation_bundle A i).erase x, u i y) <
       ∑ y ∈ (allocation_bundle A j).erase x, u i y
noncomputable def v (i : I) (x : G) : ℝ := u i x
theorem castZ (A : Alloc) (i : I) : value v A i i = (z A i : ℝ) := by
  simp only [v,value,z,Int.cast_sum]
theorem vf (X : Alloc) (i j : I) : bad X i j ↔ fails v X i j := by
  simp only [bad,z,fails,value,v,← Int.cast_sum,Int.cast_lt]

def better (X Y : Alloc) := (∀ i, z X i ≤ z Y i) ∧ ∃ i, z X i < z Y i

def block (X : Alloc) : Prop := ¬ better e X ∧
  (-35 < z X 0 → -40 < z X 1 → -152 < z X 2 →
    (z X 1 < 43 ∧ z X 2 < -69) ∨
    bad X 0 1 ∨ bad X 0 2 ∨ bad X 1 0 ∨ bad X 1 2 ∨ bad X 2 0 ∨ bad X 2 1 ∨
    better X ![1,1,1,1,2,2] ∨ better X ![1,1,2,1,2,1] ∨
    better X ![1,1,2,1,1,2] ∨ better X ![1,1,2,1,2,2])

set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 2700
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000

theorem check : ∀ i j k l m n : I, block ![i,j,k,l,m,n] := by
  unfold block better bad
  decide +kernel

theorem allCheck (X : Alloc) : block X := by
  have eq : ![X 0,X 1,X 2,X 3,X 4,X 5] = X := by funext i; fin_cases i <;> rfl
  rw [← eq]
  exact check _ _ _ _ _ _

theorem po (X : Alloc) (h : ∀ Y, ¬ better X Y) : efficient v X := by
  rintro ⟨Y,hy⟩
  apply h Y
  simpa only [better,castZ,Int.cast_le,Int.cast_lt] using hy


theorem noDom (X Y : Alloc) (hp : efficient v X) : ¬ better X Y := by
  intro dom
  apply hp
  refine ⟨Y,?_⟩
  simpa only [better,castZ,Int.cast_le,Int.cast_lt] using dom

theorem losses (X : Alloc) (hf : fair v X) (hp : efficient v X)
    (h0 : -35 < value v X 0 0) (h1 : -40 < value v X 1 1) (h2 : -152 < value v X 2 2) :
    value v X 1 1 < 43 ∧ value v X 2 2 < -69 := by
  have good (i j : I) : ¬ bad X i j := by
    intro f
    have q := (vf X i j).mp f
    rcases hf i j with t|⟨x,hx,t⟩
    · exact (not_lt_of_ge t) q.1
    exact (not_lt_of_ge t) (q.2 x hx)
  have nd (Y) := noDom X Y hp
  rw [castZ] at h0 h1 h2
  have f := (allCheck X).2 (by exact_mod_cast h0) (by exact_mod_cast h1)
    (by exact_mod_cast h2)
  simp only [good, nd, or_false] at f
  rw [castZ,castZ]
  exact_mod_cast f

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
  refine ⟨?_, Or.inr ?_, Or.inl ?_, Or.inl ?_⟩ <;>
    simp only [← vf] <;> unfold bad <;> decide +kernel

theorem fe : fair v e := by
  have ok : ∀ i j, ¬ bad e i j := by unfold bad; decide +kernel
  intro i j
  by_contra! h
  exact ok i j ((vf e i j).mpr h)

theorem prices : v 2 0 = 83 ∧ v 2 1 = -118 := by
  simp only [v]
  norm_cast

theorem levels : value v (a false false) 0 0 = -35 ∧ value v (a false false) 1 1 = 43 ∧
    value v (a false false) 2 2 = -69 := by
  simp only [castZ]
  norm_cast

theorem meet : -35 < value v e 0 0 ∧ -40 < value v e 1 1 ∧ -152 < value v e 2 2 := by
  simp only [castZ]
  norm_cast

end MannaTwoLosses
open MannaTwoLosses MixedManna MannaWindow

theorem mixed_manna_price_two_payers :
    ∃ (w : Fin 3 → Fin 6 → ℝ) (A : Corners 6),
      MannaCycle.same w ∧ cell w 0 1 A ∧ pattern w A ∧
      (w 2 0 = 83 ∧ w 2 1 = -118) ∧
      (value w (A false false) 0 0 = -35 ∧ value w (A false false) 1 1 = 43 ∧
        value w (A false false) 2 2 = -69) ∧
      (∃ X, fair w X ∧ efficient w X ∧ -35 < value w X 0 0 ∧
        -40 < value w X 1 1 ∧ -152 < value w X 2 2) ∧
      ∀ X, fair w X → efficient w X → -35 < value w X 0 0 →
        -40 < value w X 1 1 → -152 < value w X 2 2 →
        value w X 1 1 < 43 ∧ value w X 2 2 < -69 := by
  exact ⟨v,a,signs,square,arrows,prices,levels,⟨e,fe,po e (fun Y => (allCheck Y).1),meet⟩,losses⟩
