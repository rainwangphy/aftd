import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mixed_manna_efficient_cycle_obstructions

Topic: fair_division   Node: 8f063c213f3e

Provenance: original. Related work: OP-13, arXiv:1807.10684. Experiments 81466, 81486, 81489 and 81506 on restricting projected failures to Pareto-efficient witnesses.

An allocation assigns each item to exactly one agent. Write U_i(X) for the additive utility agent i gets from its own bundle in allocation X. A failure from i toward j in X means that i values its own bundle strictly below j’s bundle, and still does so for every item x belonging to either bundle after deleting x from whichever bundle contains it. Pareto efficiency of an allocation means that no other complete allocation gives every agent at least as much utility and at least one strictly more. For each Boolean high there exist real additive values for three agents on six items and three Pareto-efficient allocations A, B and C. For each item either all agents have nonnegative value for it or all have nonpositive value for it. There are failures from 0 toward 2 in A, 1 toward 0 in B, and 2 toward 1 in C. Put q = (U_0(C),U_1(A),U_2(B)) and s = (U_0(A),U_1(B),U_2(C)). For each i we have q_i ≤ s_i and there is no allocation Y with U_i(Y) > q_i for all three agents. If high is true, for each i the total value of all six items to i is strictly less than 3 times q_i. If high is false, q_i < s_i for all i and there is no allocation Y simultaneously satisfying U_0(Y) > s_0, U_1(Y) > s_1 and U_2(Y) ≥ q_2.
-/

namespace MannaPOExamples
open MixedManna MannaSplit Finset
abbrev Alloc := Fin 6 → Fin 3
def u : Bool → Fin 3 → Fin 6 → ℤ
  | false => ![![3,4,6,-4,-4,-49],![0,0,6,-19,-2,-32],![9,11,5,-3,-4,-49]]
  | true => ![![6,-7,-2,-5,0,0],![5,-4,-11,0,-3,0],![6,-6,-6,-2,-11,0]]
def a : Bool → Alloc
  | false => ![2,2,1,2,0,1]
  | true => ![2,1,0,1,0,0]
def b : Bool → Alloc
  | false => ![2,2,2,1,1,2]
  | true => ![0,1,2,1,0,0]
def c : Bool → Alloc
  | false => ![0,0,0,2,2,0]
  | true => ![1,2,0,1,0,0]
def z (t : Bool) (X : Alloc) (i : Fin 3) : ℤ :=
  ∑ x ∈ allocation_bundle X i, u t i x
def viol (t : Bool) (X : Alloc) (i j : Fin 3) : Prop :=
  z t X i < ∑ x ∈ allocation_bundle X j, u t i x ∧
    ∀ x ∈ allocation_bundle X i ∪ allocation_bundle X j,
      (∑ y ∈ (allocation_bundle X i).erase x, u t i y) <
      ∑ y ∈ (allocation_bundle X j).erase x, u t i y
def safe (t : Bool) (X Y : Alloc) : Prop :=
  (∀ i, z t X i ≤ z t Y i) → ∀ i, z t Y i ≤ z t X i
def low (t : Bool) (Y : Alloc) : Prop :=
  z t Y 0 ≤ z t (c t) 0 ∨ z t Y 1 ≤ z t (a t) 1 ∨ z t Y 2 ≤ z t (b t) 2
def block (Y : Alloc) : Prop :=
  z false Y 0 ≤ z false (a false) 0 ∨ z false Y 1 ≤ z false (b false) 1 ∨
    z false Y 2 < z false (b false) 2
noncomputable def v (t : Bool) (i : Fin 3) (x : Fin 6) : ℝ := u t i x

theorem castZ (t : Bool) (X : Alloc) (i : Fin 3) :
    value (v t) X i i = (z t X i : ℝ) := by
  simp only [v,value,z,Int.cast_sum]

theorem vf (t : Bool) (X : Alloc) (i j : Fin 3) :
    viol t X i j ↔ fails (v t) X i j := by
  simp only [v,value,viol,z,fails,← Int.cast_sum,Int.cast_lt]

theorem pe (t : Bool) (X : Alloc) (h : ∀ Y, safe t X Y) : efficient (v t) X := by
  rintro ⟨Y,he,i,hi⟩
  simp only [castZ,Int.cast_lt,Int.cast_le] at he hi
  exact hi.not_ge (h Y he i)

set_option maxHeartbeats 3600000
set_option maxRecDepth 14000

theorem protect : ∀ (t : Bool) (g h i j k l : Fin 3), let Y : Alloc := ![g,h,i,j,k,l];
    safe t (a t) Y ∧ safe t (b t) Y ∧ safe t (c t) Y ∧ low t Y ∧ block Y := by
  unfold safe low block
  decide +kernel

theorem cert (t : Bool) (Y : Alloc) :
    safe t (a t) Y ∧ safe t (b t) Y ∧ safe t (c t) Y ∧ low t Y ∧ block Y := by
  have eq : ![Y 0,Y 1,Y 2,Y 3,Y 4,Y 5] = Y := by funext l; fin_cases l <;> rfl
  simpa only [eq] using protect t (Y 0) (Y 1) (Y 2) (Y 3) (Y 4) (Y 5)

theorem above (i : Fin 3) :
    (∑ x, v true i x) < 3 * value (v true) (![c true,a true,b true] i) i i := by
  rw [castZ]
  simp only [v,← Int.cast_sum]
  exact_mod_cast (show (∑ x, u true i x) < 3 * z true (![c true,a true,b true] i) i by
    fin_cases i <;> decide +kernel)

end MannaPOExamples
open MannaPOExamples

theorem mixed_manna_efficient_cycle_obstructions :
    ∀ high : Bool, ∃ (w : Fin 3 → Fin 6 → ℝ) (A B C : Fin 6 → Fin 3),
      (∃ σ : Fin 6 → Bool, ∀ i x, if σ x then 0 ≤ w i x else w i x ≤ 0) ∧
      MixedManna.efficient w A ∧ MixedManna.efficient w B ∧ MixedManna.efficient w C ∧
      MannaSplit.fails w A 0 2 ∧ MannaSplit.fails w B 1 0 ∧ MannaSplit.fails w C 2 1 ∧
      (∀ i, MixedManna.value w (![C,A,B] i) i i ≤ MixedManna.value w (![A,B,C] i) i i) ∧
      (¬ ∃ Y, ∀ i, MixedManna.value w (![C,A,B] i) i i < MixedManna.value w Y i i) ∧
      (if high then ∀ i, (∑ x, w i x) < 3 * MixedManna.value w (![C,A,B] i) i i
       else (∀ i, MixedManna.value w (![C,A,B] i) i i < MixedManna.value w (![A,B,C] i) i i) ∧
        ¬ ∃ Y, MixedManna.value w A 0 0 < MixedManna.value w Y 0 0 ∧
          MixedManna.value w B 1 1 < MixedManna.value w Y 1 1 ∧
          MixedManna.value w B 2 2 ≤ MixedManna.value w Y 2 2) := by
  intro t
  refine ⟨v t,a t,b t,c t,?_,pe _ _ (fun Y => (cert t Y).1),pe _ _ (fun Y => (cert t Y).2.1),
    pe _ _ (fun Y => (cert t Y).2.2.1),(vf _ _ _ _).mp ?_,(vf _ _ _ _).mp ?_,
    (vf _ _ _ _).mp ?_,?_,?_,?_⟩
  · refine ⟨fun x => decide (x.val < if t then 1 else 3),?_⟩
    intro i x
    cases t <;> fin_cases i <;> fin_cases x <;> norm_num [v,u]
  · cases t <;> unfold viol <;> decide +kernel
  · cases t <;> unfold viol <;> decide +kernel
  · cases t <;> unfold viol <;> decide +kernel
  · intro i
    simp only [castZ,Int.cast_le]
    cases t <;> fin_cases i <;> decide +kernel
  · rintro ⟨Y,h⟩
    simp only [castZ,Int.cast_lt] at h
    rcases (cert t Y).2.2.2.1 with p|p|p
    · exact (h 0).not_ge p
    · exact (h 1).not_ge p
    exact (h 2).not_ge p
  cases t
  · simp only [Bool.false_eq_true,if_false]
    constructor
    · intro i
      simp only [castZ,Int.cast_lt]
      fin_cases i <;> decide +kernel
    rintro ⟨Y,h,k,l⟩
    simp only [castZ,Int.cast_lt,Int.cast_le] at h k l
    rcases (cert false Y).2.2.2.2 with p|p|p
    · exact h.not_ge p
    · exact k.not_ge p
    exact p.not_ge l
  exact MannaPOExamples.above
