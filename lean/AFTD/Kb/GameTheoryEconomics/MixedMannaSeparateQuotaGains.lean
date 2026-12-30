import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointMinimaxAlternative
import AFTD.Kb.GameTheoryEconomics.MixedMannaTwoQuotaFailures
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowPayer
import AFTD.Kb.GameTheoryEconomics.MixedMannaCutPartition
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfForwardCuts
import AFTD.Kb.GameTheoryEconomics.MixedMannaIncomingSwitch
import AFTD.Kb.GameTheoryEconomics.MixedMannaProtectedPair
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

/-!
# mixed_manna_separate_quota_gains

Topic: fair_division   Node: cd871a75bbb1

Provenance: helper lemma. IN-3505. OP-13, arXiv:1807.10684, Theorem 2 for two agents. See state/campaigns/manna3505/NOTES.md. Obstruction to replacing cyclic failures by attainability alone when trying to force two simultaneous strict minimax gains in mixed_manna_joint_minimax_alternative.

There is a three-agent, seven-item profile with additive real values, six items strictly negative to all and the last item strictly positive to all. In each row the seven absolute values are pairwise distinct. The minimax share of a row is the minimum over assignments of all items to the three agents of the largest of the three bundle values in that row. All shares are negative. For each designated agent there is a complete assignment giving every agent at least its share and that designated agent strictly more than its share. No assignment giving all three their shares weakly gives two distinct agents strictly more than their shares.
-/

namespace MannaSeparate
open MannaGuarantee MannaBoundary MannaLink MixedManna Finset
set_option maxHeartbeats 2000000

abbrev I := Fin 3
abbrev G := Fin 7
abbrev A := G → I

def u : I → G → ℤ :=
  ![![-24,-21,-25,-19,-29,-23,14],![-23,-22,-26,-21,-25,-24,8],![-20,-22,-25,-26,-23,-19,7]]

def c : I → ℤ := ![-40,-43,-42]
noncomputable def v (i : I) (x : G) : ℝ := u i x
def z (P : A) (i j : I) := ∑ x ∈ allocation_bundle P j, u i x
def sharePart : I → A :=
  ![![0,0,2,1,2,1,2],![0,0,2,1,2,1,2],![0,0,2,2,1,1,2]]
def give : I → A :=
  ![![0,1,0,1,2,2,0],![1,0,1,0,2,2,1],![2,0,1,0,1,2,1]]

def test (P : A) :=
  (∀ i, ∃ j, c i ≤ z P i j) ∧
  ((∀ i, c i ≤ z P i i) → ∀ i j, i ≠ j → c i < z P i i → z P j j ≤ c j)

set_option synthInstance.maxHeartbeats 180000 in
set_option synthInstance.maxSize 7000 in
lemma checkAll : ∀ a b d e f g h, test ![a,b,d,e,f,g,h] := by
  unfold test
  decide +kernel

lemma checked (P : A) : test P := by
  have eq : P = ![P 0,P 1,P 2,P 3,P 4,P 5,P 6] := by
    funext x; fin_cases x <;> rfl
  rw [eq]
  exact checkAll _ _ _ _ _ _ _

lemma cast (P : A) (i j : I) : value v P i j = (z P i j : ℝ) := by
  simp only [value,v,z,Int.cast_sum]

end MannaSeparate
open MannaSeparate MannaGuarantee MannaBoundary MannaLink MixedManna Finset

theorem mixed_manna_separate_quota_gains :
    ∃ (w : Fin 3 → Fin 7 → ℝ) (t : Fin 3 → ℝ),
      (∀ i x, if x = 6 then 0 < w i x else w i x < 0) ∧
      (∀ i x y, |w i x| = |w i y| → x = y) ∧
      (∀ i, t i < 0 ∧ covers w i (t i) ∧ ∃ P, ∀ j, value w P i j ≤ t i) ∧
      (∀ i, ∃ P, (∀ j, t j ≤ own w j P) ∧ t i < own w i P) ∧
      (∀ P, (∀ i, t i ≤ own w i P) → ∀ i j, i ≠ j → t i < own w i P → own w j P ≤ t j) := by
  refine ⟨v,fun i => (c i : ℝ),?_,?_,?_,?_,?_⟩
  all_goals try dsimp only
  · have h : ∀ i x, if x = 6 then 0 < u i x else u i x < 0 := by decide +kernel
    intro i x
    simpa [v] using h i x
  · have h : ∀ i x y, |u i x| = |u i y| → x = y := by decide +kernel
    intro i x y e
    apply h i x y
    unfold v at e
    exact_mod_cast e
  · have neg : ∀ i, c i < 0 := by decide +kernel
    have top : ∀ i j, z (sharePart i) i j ≤ c i := by decide +kernel
    intro i
    refine ⟨by exact_mod_cast neg i,?_,sharePart i,?_⟩
    · intro P
      obtain ⟨j,h⟩ := (checked P).1 i
      exact ⟨j,by rw [MannaSeparate.cast]; exact_mod_cast h⟩
    · intro j
      rw [MannaSeparate.cast]
      exact_mod_cast top i j
  · have h : ∀ i, (∀ j, c j ≤ z (give i) j j) ∧ c i < z (give i) i i := by decide +kernel
    intro i
    refine ⟨give i,?_,?_⟩
    · intro j
      rw [own,MannaSeparate.cast]
      exact_mod_cast (h i).1 j
    · rw [own,MannaSeparate.cast]
      exact_mod_cast (h i).2
  · intro P q i j ij h
    have e (l) := q l
    simp only [own,MannaSeparate.cast] at e h ⊢
    exact_mod_cast (checked P).2 (fun l => by exact_mod_cast e l) i j ij (by exact_mod_cast h)
