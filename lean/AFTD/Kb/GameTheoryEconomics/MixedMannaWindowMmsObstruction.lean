import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowOfSelectingBuyer
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowOfRemaining
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowSmallItems
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowSmallResidual
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary

/-!
# mixed_manna_window_mms_obstruction

Topic: fair_division   Node: 1c829ad892a7

Provenance: helper lemma. OP-13, arXiv:1807.10684 (two-agent EF1 and integral efficiency). IN-3215, testing joint utility thresholds with a floor on the center of the price square. Threshold obstruction for the half-swap method using both pivots. Experiment 86675.

For three additive rows w on eight items and a price square A there is an example satisfying MannaBuyer.residual w 0 1 A, with utility 16 for 2 at 00. While keeping utility at least 16 for agent 2, there exists a division where 0 values each leaf bundle at least 6, and another division where 1 values each leaf bundle at least 9. Every complete division giving 2 at least 16 gives 0 at most 4 on its own bundle or gives 1 at most 6 on its own bundle.
-/

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 4000
set_option maxRecDepth 10000
namespace MannaCap
open Finset MixedManna MannaSplit
abbrev I := Fin 3
abbrev G := Fin 8
abbrev Alloc := G → I
def u : I → G → ℤ := ![![24,-24,2,2,6,0,2,0],![20,-20,3,3,0,6,0,6],![24,-20,3,3,10,6,2,6]]
noncomputable def v : I → G → ℝ := fun i t => (u i t : ℝ)
def a : MannaWindow.Corners 8 := fun r s =>
  ![if r then 0 else 2, if s then 1 else 2,1,1,2,1,2,1]
def z (i : I) (S : Finset G) : ℤ := ∑ t ∈ S, u i t
def w (X : Alloc) (i j : I) := z i (allocation_bundle X j)
theorem cv (i : I) (S : Finset G) :
    (∑ t ∈ S, v i t) = (z i S : ℝ) := by simp only [v,z,Int.cast_sum]
theorem cw (X : Alloc) (i j : I) : value v X i j = (w X i j : ℝ) := cv _ _

def bad (X : Alloc) (i j : I) : Prop :=
  w X i i < w X i j ∧ ∀ t ∈ allocation_bundle X i ∪ allocation_bundle X j,
    z i ((allocation_bundle X i).erase t) < z i ((allocation_bundle X j).erase t)

theorem fail (X : Alloc) (i j : I) (f : bad X i j) : fails v X i j := by
  refine ⟨?_,?_⟩
  · rw [cw,cw]
    exact_mod_cast f.1
  intro t ht
  rw [cv,cv]
  exact_mod_cast f.2 t ht

theorem levels :
    value v (a false false) 0 0 = 0 ∧ value v (a false false) 1 1 = 18 ∧
    value v (a false false) 2 2 = 16 ∧ value v (a false false) 1 0 = 0 := by
  have d : w (a false false) 0 0 = 0 ∧ w (a false false) 1 1 = 18 ∧
      w (a false false) 2 2 = 16 ∧ w (a false false) 1 0 = 0 := by decide +kernel
  simp only [cw]
  exact_mod_cast d

theorem res : MannaBuyer.residual v 0 1 a := by
  have cell : MannaWindow.cell v 0 1 a := by
    refine ⟨by decide,by decide,by decide,by decide,?_⟩
    have h : ∀ r s t i, u i t ≤ u (a r s t) t := by decide +kernel
    intro r s t i
    unfold v
    exact_mod_cast h r s t i
  obtain ⟨x,y,h,r⟩ := levels
  have p : v 2 0 = 24 := by
    rw [v,show u 2 0 = 24 by rfl]; norm_num
  have q : v 2 1 = -20 := by
    rw [v,show u 2 1 = -20 by rfl]; norm_num
  refine ⟨?_,cell,by linarith,by linarith,?_,?_,?_,?_,?_⟩
  · let sg : G → Bool := fun t => decide (t ≠ 1)
    refine ⟨sg,?_⟩
    have b : ∀ i t, if sg t then 0 ≤ u i t else u i t ≤ 0 := by unfold sg; decide +kernel
    intro i t
    have k := b i t
    unfold v
    split <;> rename_i ht <;> simp only [ht,if_true] at k <;> exact_mod_cast k
  · refine ⟨?_,Or.inr ?_,Or.inl ?_,Or.inl ?_⟩ <;> apply fail <;> unfold bad <;> decide +kernel
  · rintro ⟨t,_,_,_,e,b,_⟩
    by_cases ht : t = 0
    · rw [ht] at b
      linarith
    have d : ∀ t, t ≠ 0 → u 0 t ≤ 6 := by decide +kernel
    have k : v 0 t ≤ 6 := by unfold v; exact_mod_cast d t ht
    linarith
  · rintro ⟨t,D,ht,_,_,_,_,b,⟨l,_,_⟩,_⟩
    have hh := cell.2.2.2.2 false false t 1
    rw [ht] at hh
    linarith
  · intro agg
    let S := ((univ.erase (0:G)).erase 1)
    have b : (∑ t ∈ S, v 2 t) ≤ MannaWalk.spread v 0 1 2 :=
      sum_le_sum fun t _ => le_abs_self _
    rw [cv,show z 2 S = 30 by unfold S; decide +kernel] at b
    norm_num at b
    have k := agg.2.2
    split at k <;> linarith
  · rintro ⟨H,K,_,ek,_,hk,_⟩
    have hK := hk {0,1,2,3,5,7} (by decide)
    rw [cv,show z 1 {0,1,2,3,5,7} = 18 by decide +kernel] at hK
    norm_num at hK
    rcases ek with hh|⟨L,hl,_,hh⟩ <;> linarith

theorem cap (X : Alloc) (hc : 16 ≤ value v X 2 2) :
    value v X 0 0 ≤ 4 ∨ value v X 1 1 ≤ 6 := by
  by_contra! hi
  rw [cw] at hc
  simp only [cw] at hi
  have d0 : 4 < w X 0 0 := by exact_mod_cast hi.1
  have d1 : 6 < w X 1 1 := by exact_mod_cast hi.2
  have d2 : 16 ≤ w X 2 2 := by exact_mod_cast hc
  have test : ∀ S : Finset G,
      (1 ∈ S → 0 ∉ S → z 0 S ≤ 4 ∧ z 1 S ≤ 6 ∧ z 2 S < 16) ∧
      ((0 ∈ S ↔ 1 ∈ S) → (4 < z 0 S →
        10 ≤ z 2 S ∨ (8 ≤ z 2 S ∧ 2 ∈ S ∧ 3 ∈ S)) ∧
        (6 < z 1 S → 9 ≤ z 2 S) ∧
        (6 < z 1 S → 2 ∉ S → 3 ∉ S → 12 ≤ z 2 S)) := by decide +kernel
  have eq : X 0 = X 1 := by
    by_contra h
    have k := (test (allocation_bundle X (X 1))).1 (by simp [allocation_bundle])
      (by simp [allocation_bundle,h])
    generalize h1 : X 1 = j at k
    fin_cases j
    · exact (not_lt_of_ge k.1) d0
    · exact (not_lt_of_ge k.2.1) d1
    · exact (not_lt_of_ge d2) k.2.2
  have pair (i : I) := (test (allocation_bundle X i)).2 (by simp [allocation_bundle,eq])
  have tot : w X 2 0 + w X 2 1 + w X 2 2 = 34 := by
    have e : (∑ i, w X 2 i) = z 2 univ := by
      simp only [w,z,allocation_bundle,sum_filter]
      rw [sum_comm]
      simp
    rw [Fin.sum_univ_three,show z 2 univ = 34 by decide +kernel] at e
    exact e
  unfold w at d2 tot
  have neq (t : G) (ht : t ∈ allocation_bundle X 0) : t ∉ allocation_bundle X 1 := by
    simp [allocation_bundle] at ht
    simp [allocation_bundle,ht]
  rcases (pair 0).1 d0 with g | ⟨g,g0,g1⟩
  · linarith only [tot,d2,g,(pair 1).2.1 d1]
  linarith only [tot,d2,g,(pair 1).2.2 d1 (neq _ g0) (neq _ g1)]

end MannaCap
open MixedManna MannaCap

theorem mixed_manna_window_mms_obstruction :
    ∃ (w : Fin 3 → Fin 8 → ℝ) (A : MannaWindow.Corners 8),
      MannaBuyer.residual w 0 1 A ∧ MixedManna.value w (A false false) 2 2 = 16 ∧
      (∃ X, 16 ≤ MixedManna.value w X 2 2 ∧ 6 ≤ MixedManna.value w X 0 0 ∧
        6 ≤ MixedManna.value w X 0 1) ∧
      (∃ Y, 16 ≤ MixedManna.value w Y 2 2 ∧ 9 ≤ MixedManna.value w Y 1 0 ∧
        9 ≤ MixedManna.value w Y 1 1) ∧
      ∀ B, 16 ≤ MixedManna.value w B 2 2 →
        MixedManna.value w B 0 0 ≤ 4 ∨ MixedManna.value w B 1 1 ≤ 6 := by
  let X : Alloc := ![2,2,1,1,0,2,1,2]
  let Y : Alloc := ![2,2,1,0,2,1,2,0]
  have tx : 16 ≤ w X 2 2 ∧ 6 ≤ w X 0 0 ∧ 6 ≤ w X 0 1 := by unfold X; decide +kernel
  have ty : 16 ≤ w Y 2 2 ∧ 9 ≤ w Y 1 0 ∧ 9 ≤ w Y 1 1 := by unfold Y; decide +kernel
  refine ⟨v,a,res,levels.2.2.1,⟨X,?_⟩,⟨Y,?_⟩,cap⟩
  · simp only [cw]
    exact_mod_cast tx
  simp only [cw]
  exact_mod_cast ty
