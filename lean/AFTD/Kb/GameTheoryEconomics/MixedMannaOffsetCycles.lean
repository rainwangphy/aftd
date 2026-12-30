import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaNegativeCycleObstruction
import AFTD.Kb.GameTheoryEconomics.NotMixedMannaCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfStageTriangle
import AFTD.Kb.GameTheoryEconomics.MixedMannaNoReverseStages
import AFTD.Kb.GameTheoryEconomics.MixedMannaComplaintPath
import AFTD.Kb.GameTheoryEconomics.MixedMannaQualifiedEndpoint
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfMinimax
import AFTD.Kb.GameTheoryEconomics.MixedMannaMinimaxFrontier
import AFTD.Kb.GameTheoryEconomics.MixedMannaPrescribedAgentMinimax
import AFTD.Kb.GameTheoryEconomics.MixedMannaLastPairedBarrier
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstStepTop
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mixed_manna_offset_cycles

Topic: fair_division   Node: 12ce8e2e380d

Provenance: helper lemma. IN-3423, OP-13, arXiv:1807.10684. Internal step in the analysis of tied levels for mixed_manna_stage_triangle. See state/campaigns/ef1_po_mixed_manna_three_agents/in3423.md.

In two separate weak common sign ten-item profiles, there are three cyclic EF1 failures. In each failure the source and the agent outside the compared pair both obtain the common threshold. At positive threshold nine no allocation gives everyone at least the threshold. At negative threshold minus eight the box is nonempty but every allocation in it has equality in all coordinates. EF1 allows deleting at most one item in total from the compared bundles.
-/

namespace MannaShift
open Finset MixedManna MannaBoundary MannaSplit MannaCycle
abbrev I := Fin 3
abbrev G := Fin 10
abbrev Alloc := G → I
def u (t : Bool) (i : I) (x : G) :=
  (if t then MannaNegative.u i x else MannaBlock.u i x) - (if x = 9 then 1 else 0)
def z (t : Bool) (A : Alloc) (i j : I) : ℤ := ∑ x ∈ allocation_bundle A j, u t i x
noncomputable def v (t : Bool) (i : I) (x : G) : ℝ := u t i x
def bad (t : Bool) (A : Alloc) (i j : I) :=
  z t A i i < z t A i j ∧ ∀ x ∈ allocation_bundle A i ∪ allocation_bundle A j,
    (∑ y ∈ (allocation_bundle A i).erase x, u t i y) <
     ∑ y ∈ (allocation_bundle A j).erase x, u t i y
def witness (r : Profile 10) (a : ℝ) (i j k : I) (X : Alloc) :=
  fails r X i j ∧ own r i X = a ∧ own r k X = a
theorem cert (t : Bool) (a : ℤ) (i j k : I) (X : Alloc)
    (h : bad t X i j ∧ z t X i i = a ∧ z t X k k = a) :
    witness (v t) a i j k X := by
  simp only [witness,own,fails,value,v,← Int.cast_sum,Int.cast_lt,Int.cast_inj]
  exact h

theorem sig (t : Bool) : same (v t) := by
  let σ : G → Bool := fun x => if t then decide (x = 9) else decide (x ≠ 9)
  have p : ∀ (b : Bool) i x, if (if b then decide (x = (9:G)) else decide (x ≠ 9)) = true then
      0 ≤ u b i x else u b i x ≤ 0 := by decide +kernel
  exact ⟨σ,fun i x => by simpa [v,σ] using p t i x⟩

theorem empty : ¬ ∃ P, ∀ i, 9 ≤ own (v false) i P := by
  rintro ⟨P,p⟩
  refine MannaBlock.noBox ⟨P,fun i => (p i).trans ?_⟩
  apply sum_le_sum
  intro x _
  change (↑(u false i x) : ℝ) ≤ ↑(MannaBlock.u i x)
  simp only [Int.cast_le,u,Bool.false_eq_true,if_false]
  split <;> omega

theorem rigid (P : Alloc) (p : ∀ i, -8 ≤ own (v true) i P) :
    ∀ i, own (v true) i P = -8 := by
  have l : ∀ i, -8 ≤ MannaNegative.z P i i := by
    intro i
    have h := p i
    simp only [own,value,v,← Int.cast_sum] at h
    have b : -8 ≤ z true P i i := by exact_mod_cast h
    refine b.trans (sum_le_sum ?_)
    intro x _
    simp only [u,if_true]
    split <;> omega
  have e := MannaNegative.exact_box P l
  have r : ∀ i j, z true (MannaNegative.want i) j j = -8 := by decide +kernel
  intro i
  have x : z true P i i = -8 := by rw [e]; exact r _ _
  simp only [own,value,v,← Int.cast_sum]
  exact_mod_cast x
end MannaShift

open MannaBoundary MannaShift

theorem mixed_manna_offset_cycles :
    (∃ (r : Fin 3 → Fin 10 → ℝ) (A B C : Fin 10 → Fin 3),
       MannaCycle.same r ∧ witness r 9 0 1 2 A ∧ witness r 9 1 2 0 B ∧ witness r 9 2 0 1 C ∧
       ¬ ∃ P, ∀ i, 9 ≤ own r i P) ∧
    (∃ (r : Fin 3 → Fin 10 → ℝ) (A B C : Fin 10 → Fin 3),
       MannaCycle.same r ∧ witness r (-8) 0 1 2 A ∧ witness r (-8) 1 2 0 B ∧ witness r (-8) 2 0 1 C ∧
       (∀ i, -8 ≤ own r i A) ∧ (∀ P, (∀ i, -8 ≤ own r i P) → ∀ i, own r i P = -8)) := by
  constructor
  · refine ⟨v false,MannaBlock.a,MannaBlock.b,MannaBlock.c,sig _,?_,?_,?_,MannaShift.empty⟩
    · exact_mod_cast cert false 9 0 1 2 MannaBlock.a (by unfold bad; decide +kernel)
    · exact_mod_cast cert false 9 1 2 0 MannaBlock.b (by unfold bad; decide +kernel)
    · exact_mod_cast cert false 9 2 0 1 MannaBlock.c (by unfold bad; decide +kernel)
  · refine ⟨v true,MannaNegative.a,MannaNegative.b,MannaNegative.c,sig _,?_,?_,?_,?_,rigid⟩
    · exact_mod_cast cert true (-8) 0 1 2 MannaNegative.a (by unfold bad; decide +kernel)
    · exact_mod_cast cert true (-8) 1 2 0 MannaNegative.b (by unfold bad; decide +kernel)
    · exact_mod_cast cert true (-8) 2 0 1 MannaNegative.c (by unfold bad; decide +kernel)
    intro i
    have h : -8 ≤ z true MannaNegative.a i i :=
      (show ∀ j, -8 ≤ z true MannaNegative.a j j by decide +kernel) i
    simp only [own,MixedManna.value,v,← Int.cast_sum]
    exact_mod_cast h
