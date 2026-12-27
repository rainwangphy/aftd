import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mixed_manna_pareto_cycle_slack

Topic: fair_division   Node: 3bde2bb1112d

Provenance: original. Related work: OP-13, arXiv:1807.10684. Experiments 81606, 81616. Tests if restricting all cyclic witnesses to Pareto-efficient assignments allows dropping the boundary condition on strict inequalities.

An allocation assigns each item to exactly one agent. Write U_i(X) for the additive utility agent i gets from its own bundle in allocation X. A failure from i toward j in X means that i values its own bundle strictly below j’s bundle, and still does so for every item x belonging to either bundle after deleting x from whichever bundle contains it. Pareto efficiency of an allocation means that no other complete allocation gives every agent at least as much utility and at least one strictly more. There exist real additive values for three agents and five items, with items 0 and 1 nonnegative for every agent and items 2, 3 and 4 nonpositive for every agent and Pareto-efficient allocations A, B, C with failures from 0 toward 1 in A, 1 toward 2 in B and 2 toward 0 in C. We have U_0(B) < U_0(A), U_1(C) = U_1(B) and U_2(C) < U_2(A). There is no allocation Y simultaneously satisfying U_0(Y) > U_0(B), U_1(Y) > U_1(C), U_2(Y) > U_2(C). Also there is no allocation Y simultaneously satisfying U_0(Y) > U_0(A), U_1(Y) > U_1(C), U_2(Y) ≥ U_2(C).
-/

namespace MannaRed
open MixedManna MannaSplit Finset
abbrev Alloc := Fin 5 → Fin 3
def u : Fin 3 → Fin 5 → ℤ :=
  ![![0,0,-4,-2,-1],![3,3,-6,-1,-1],![4,4,-8,-2,-1]]
def a : Alloc := ![2,2,2,0,0]
def b : Alloc := ![2,2,0,2,2]
def c : Alloc := ![1,1,1,2,2]
def z (X : Alloc) (i : Fin 3) : ℤ := ∑ x ∈ allocation_bundle X i, u i x
def viol (X : Alloc) (i j : Fin 3) : Prop :=
  z X i < ∑ x ∈ allocation_bundle X j, u i x ∧
    ∀ x ∈ allocation_bundle X i ∪ allocation_bundle X j,
      (∑ y ∈ (allocation_bundle X i).erase x, u i y) <
      ∑ y ∈ (allocation_bundle X j).erase x, u i y
def safe (X Y : Alloc) : Prop :=
  (∀ i, z X i ≤ z Y i) → ∀ i, z Y i ≤ z X i
def low (Y : Alloc) : Prop := z Y 0 ≤ z b 0 ∨ z Y 1 ≤ z c 1 ∨ z Y 2 ≤ z c 2
def block (Y : Alloc) : Prop := z Y 0 ≤ z a 0 ∨ z Y 1 ≤ z c 1 ∨ z Y 2 < z c 2
noncomputable def v (i : Fin 3) (x : Fin 5) : ℝ := u i x

theorem castZ (X : Alloc) (i : Fin 3) :
    value v X i i = (z X i : ℝ) := by
  simp only [v,value,z,Int.cast_sum]

theorem vf (X : Alloc) (i j : Fin 3) :
    viol X i j ↔ fails v X i j := by
  simp only [v,value,viol,z,fails,← Int.cast_sum,Int.cast_lt]

theorem pe (X : Alloc) (h : ∀ Y, safe X Y) : efficient v X := by
  rintro ⟨Y,he,i,hi⟩
  simp only [castZ,Int.cast_lt,Int.cast_le] at he hi
  exact hi.not_ge (h Y he i)

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

theorem protect : ∀ g h i j k : Fin 3, let Y : Alloc := ![g,h,i,j,k];
    safe a Y ∧ safe b Y ∧ safe c Y ∧ low Y ∧ block Y := by
  unfold safe low block
  decide +kernel

theorem cert (Y : Alloc) : safe a Y ∧ safe b Y ∧ safe c Y ∧ low Y ∧ block Y := by
  have eq : ![Y 0,Y 1,Y 2,Y 3,Y 4] = Y := by funext l; fin_cases l <;> rfl
  simpa only [eq] using protect (Y 0) (Y 1) (Y 2) (Y 3) (Y 4)
end MannaRed
open MannaRed

theorem mixed_manna_pareto_cycle_slack :
    ∃ (w : Fin 3 → Fin 5 → ℝ) (A B C : Fin 5 → Fin 3),
      (∀ (i : Fin 3) (x : Fin 5), if x.val < 2 then 0 ≤ w i x else w i x ≤ 0) ∧
      MixedManna.efficient w A ∧ MixedManna.efficient w B ∧ MixedManna.efficient w C ∧
      MannaSplit.fails w A 0 1 ∧ MannaSplit.fails w B 1 2 ∧ MannaSplit.fails w C 2 0 ∧
      MixedManna.value w B 0 0 < MixedManna.value w A 0 0 ∧
      MixedManna.value w C 1 1 = MixedManna.value w B 1 1 ∧
      MixedManna.value w C 2 2 < MixedManna.value w A 2 2 ∧
      (¬ ∃ Y, MixedManna.value w B 0 0 < MixedManna.value w Y 0 0 ∧
        MixedManna.value w C 1 1 < MixedManna.value w Y 1 1 ∧
        MixedManna.value w C 2 2 < MixedManna.value w Y 2 2) ∧
      (¬ ∃ Y, MixedManna.value w A 0 0 < MixedManna.value w Y 0 0 ∧
        MixedManna.value w C 1 1 < MixedManna.value w Y 1 1 ∧
        MixedManna.value w C 2 2 ≤ MixedManna.value w Y 2 2) := by
  refine ⟨MannaRed.v,MannaRed.a,MannaRed.b,MannaRed.c,?_,
    MannaRed.pe _ (fun Y => (MannaRed.cert Y).1),MannaRed.pe _ (fun Y => (MannaRed.cert Y).2.1),
    MannaRed.pe _ (fun Y => (MannaRed.cert Y).2.2.1),(MannaRed.vf _ _ _).mp ?_,
    (MannaRed.vf _ _ _).mp ?_,(MannaRed.vf _ _ _).mp ?_,?_,?_,?_,?_,?_⟩
  · intro i x
    fin_cases i <;> fin_cases x <;> norm_num [MannaRed.v,MannaRed.u]
  · unfold MannaRed.viol; decide +kernel
  · unfold MannaRed.viol; decide +kernel
  · unfold MannaRed.viol; decide +kernel
  · simp only [MannaRed.castZ,Int.cast_lt]; decide +kernel
  · simp only [MannaRed.castZ,Int.cast_inj]; decide +kernel
  · simp only [MannaRed.castZ,Int.cast_lt]; decide +kernel
  · rintro ⟨Y,h,k,l⟩
    simp only [MannaRed.castZ,Int.cast_lt] at h k l
    rcases (MannaRed.cert Y).2.2.2.1 with p|p|p
    · exact h.not_ge p
    · exact k.not_ge p
    exact l.not_ge p
  rintro ⟨Y,h,k,l⟩
  simp only [MannaRed.castZ,Int.cast_lt,Int.cast_le] at h k l
  rcases (MannaRed.cert Y).2.2.2.2 with p|p|p
  · exact h.not_ge p
  · exact k.not_ge p
  exact p.not_ge l
