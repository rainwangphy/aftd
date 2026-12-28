import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaSupportedIsEfficient
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceSquare
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# mixed_manna_two_positive_agents

Topic: fair_division   Node: b8857060cef3

Provenance: original. Related work: OP-13, arXiv:1807.10684. Experiments 84438, 84439, 84441 and 84473 on which two agents can be protected at a price square.

There is a three-agent profile of additive real values on six items. Every item is either strictly positive for all or strictly negative for all. An allocation supported by positive weights (every item maximizes weighted value at its owner) is Pareto efficient, gives all agents zero utility and is envy free. For every two distinct agents there is an EF1 allocation making both strictly positive. There is also a supported Pareto-efficient allocation making both strictly positive and satisfying EF1 in both directions between those two. Yet at every complete allocation satisfying both EF1 and Pareto efficiency at most one agent has strictly positive utility.
-/

namespace MannaCount
open Finset MixedManna MannaSplit MannaCycle

abbrev I := Fin 3
abbrev G := Fin 6
abbrev Alloc := G → I

def u : I → G → ℤ :=
  ![![32,-31,2,1,-4,-7],![29,-25,3,1,-4,-9],![32,-25,3,1,-9,-7]]

def a : MannaWindow.Corners 6 := fun r s =>
  ![if r then 0 else 2,if s then 1 else 2,1,1,0,0]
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


def e : Alloc := ![2,2,1,1,1,2]
def f : I → Alloc := ![![0,0,1,2,0,0], ![1,1,0,2,1,1], ![2,2,0,1,2,2]]
def b : I → Alloc := ![![2,2,1,1,0,0], ![0,1,2,2,1,1], ![0,2,1,1,0,0]]
def witness (j k : I) : Alloc := ![k,k,j,j,k,k]
def few (X : Alloc) := (fast X 0 ≤ 0 ∧ fast X 1 ≤ 0) ∨
  (fast X 0 ≤ 0 ∧ fast X 2 ≤ 0) ∨ (fast X 1 ≤ 0 ∧ fast X 2 ≤ 0)

def block (X : Alloc) : Prop :=
  (few X ∨ gap X 0 1 ∨ gap X 0 2 ∨ gap X 1 0 ∨ gap X 1 2 ∨ gap X 2 0 ∨ gap X 2 1 ∨
   better X ![1,1,2,0,0,0] ∨ better X ![1,1,0,1,1,2] ∨ better X ![1,1,1,0,1,2] ∨
   better X ![2,2,0,2,1,2] ∨ better X ![2,2,2,0,1,2])

set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 2700
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000

theorem check : ∀ i j k l m n : I, block ![i,j,k,l,m,n] := by
  unfold block few better gap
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
  refine ⟨fun x => decide (x ≠ 1 ∧ x < 4),?_⟩
  have sign : ∀ i x, if decide (x ≠ 1 ∧ x < 4) then 0 ≤ u i x else u i x ≤ 0 := by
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
  refine ⟨?_, Or.inl ?_, Or.inl ?_, Or.inl ?_⟩ <;>
    simp only [← vf] <;> unfold gap <;> decide +kernel

theorem prices : 0 < v 2 0 ∧ v 2 1 < 0 := by
  simp only [v]
  norm_cast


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


theorem limited (X : Alloc) (h : fair v X) (p : efficient v X) :
    ∀ i j : I, i ≠ j → 0 < value v X i i → value v X j j ≤ 0 := by
  have b := allCheck X
  simp only [block,nogap X h,nd X p,or_false] at b
  simp only [few,quick] at b
  simp only [castZ,Int.cast_pos,Int.cast_nonpos]
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> omega


def weights (k i : I) : ℤ := if k = 1 ∧ i ≠ 1 then 2 else 1
theorem support (X : Alloc) (k : I)
    (top : ∀ t i, weights k i * u i t ≤ weights k (X t) * u (X t) t) :
    MannaMesh.supports v X := by
  have pos : ∀ i j, 0 < weights i j := by decide
  refine ⟨fun i => (weights k i : ℝ),fun i => ?_,fun t i => ?_⟩
  · change 0 < (weights k i : ℝ)
    exact_mod_cast pos k i
  change (weights k i : ℝ) * (u i t : ℝ) ≤ (weights k (X t) : ℝ) * (u (X t) t : ℝ)
  exact_mod_cast top t i

theorem poB (k : I) : MannaMesh.supports v (b k) := by
  apply support _ k
  revert k
  decide +kernel

theorem zero : MannaMesh.supports v e ∧ (∀ i, value v e i i = 0) ∧
    (∀ i j, value v e i j ≤ value v e i i) := by
  refine ⟨support _ 0 (by decide +kernel),?_,?_⟩
  · simp only [castZ,Int.cast_eq_zero]
    decide +kernel
  simp only [value,v,← Int.cast_sum,Int.cast_le]
  decide +kernel

theorem separate (i j : I) (ne : i ≠ j) :
    (∃ X, fair v X ∧ 0 < value v X i i ∧ 0 < value v X j j) ∧
    (∃ X, MannaMesh.supports v X ∧ efficient v X ∧ 0 < value v X i i ∧ 0 < value v X j j ∧
      ¬ fails v X i j ∧ ¬ fails v X j i) := by
  have third : ∀ i j : I, i ≠ j → ∃ k : I, i ≠ k ∧ j ≠ k := by decide
  obtain ⟨k,l,r⟩ := third i j ne
  have stats : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
      0 < z (f k) i ∧ 0 < z (f k) j ∧ 0 < z (b k) i ∧ 0 < z (b k) j ∧
      ¬ gap (b k) i j ∧ ¬ gap (b k) j i := by unfold gap; decide +kernel
  have hf : ∀ k i j, ¬ gap (f k) i j := by unfold gap; decide +kernel
  obtain ⟨a1,a2,t⟩ := stats i j k ne l r
  refine ⟨⟨f k,free _ (hf k),?_⟩,⟨b k,poB k,MannaMesh.weightsEff v _ (poB k),?_⟩⟩
  · simpa only [castZ,Int.cast_pos] using And.intro a1 a2
  simpa only [castZ,Int.cast_pos,← vf] using t

theorem attack (i j : I) (ne : i ≠ j) :
    ∃ X, value v (a false false) 0 0 ≤ value v X 0 0 ∧
      value v (a true true) 1 1 ≤ value v X 1 1 ∧
      value v (a true false) 2 2 ≤ value v X 2 2 ∧ fails v X i j ∧ value v X i i = 0 := by
  have cert : ∀ i j : I, i ≠ j → ∃ k : I, inBox (witness j k) ∧
      gap (witness j k) i j ∧ z (witness j k) i = 0 := by
    unfold inBox gap
    decide +kernel
  obtain ⟨k,⟨a1,a2,a3⟩,a4,a5⟩ := cert i j ne
  refine ⟨witness j k,?_⟩
  simpa only [castZ,Int.cast_le,Int.cast_eq_zero,← vf] using
    And.intro a1 (And.intro a2 (And.intro a3 (And.intro a4 a5)))

end MannaCount
open MannaCount MixedManna

theorem mixed_manna_two_positive_agents :
    ∃ w : Fin 3 → Fin 6 → ℝ,
      (∀ x, (∀ i, 0 < w i x) ∨ (∀ i, w i x < 0)) ∧
      (∃ X, MannaMesh.supports w X ∧ MixedManna.efficient w X ∧ (∀ i, MixedManna.value w X i i = 0) ∧
        (∀ i j, MixedManna.value w X i j ≤ MixedManna.value w X i i)) ∧
      (∀ i j : Fin 3, i ≠ j →
        (∃ X, MixedManna.fair w X ∧ 0 < MixedManna.value w X i i ∧ 0 < MixedManna.value w X j j) ∧
        (∃ X, MannaMesh.supports w X ∧ MixedManna.efficient w X ∧ 0 < MixedManna.value w X i i ∧ 0 < MixedManna.value w X j j ∧
          ¬ MannaSplit.fails w X i j ∧ ¬ MannaSplit.fails w X j i)) ∧
      ∀ X, MixedManna.fair w X → MixedManna.efficient w X →
        ∀ i j, i ≠ j → 0 < MixedManna.value w X i i → MixedManna.value w X j j ≤ 0 := by
  refine ⟨MannaCount.v,?_,⟨e,MannaCount.zero.1,MannaMesh.weightsEff _ _ MannaCount.zero.1,MannaCount.zero.2⟩,separate,limited⟩
  simp only [MannaCount.v,Int.cast_pos,Int.cast_lt_zero]
  decide +kernel
