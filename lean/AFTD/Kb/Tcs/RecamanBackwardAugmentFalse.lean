import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanBackwardAugmentProperty
import AFTD.Kb.Tcs.RecamanBackwardBlockWitnessClassification
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# recaman_backward_augment_false

Topic: combinatorics   Node: f30f0387dc09

Provenance: helper lemma.

Some finite sign walk and valid matching of its earlier witnessed up-steps admit no strictly backward-in-time augmenting path for the next witnessed up-step.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 0


def recamanBlockF (i : Fin 37) : Fin 37 :=
  if i = 7 then 4 else if i = 18 then 15 else if i = 28 then 25 else
  if i = 30 then 23 else if i = 31 then 22 else if i = 34 then 33 else
  if i = 35 then 21 else 0

def recamanBlockEligible (i j : Fin 37) : Prop :=
  j ∈ finite_walk_down_steps recamanBlockU ∧ j < i ∧
  |recamanBlockU j.castSucc - recamanBlockU i.castSucc| ≤ (1 : ℤ) ∧
  ∀ s : Fin 38, finite_walk_witness recamanBlockU s i → s ≤ j.castSucc

def recamanBlockS : Finset (Fin 37) := {18,30,34,36}

theorem recamanBlockPrevEq :
    (finite_walk_witnessed_up_steps recamanBlockU).filter (fun i => i < (36 : Fin 37)) =
      {7,18,28,30,31,34,35} := by
  classical
  ext i
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hi,hlt⟩
    simp only [finite_walk_witnessed_up_steps, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨hup,s,hs⟩ := hi
    have hc := recaman_backward_block_witness_classification i s hup hs
    rcases hc with h | h | h | h | h | h | h | h <;> simp_all
  · intro hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by decide⟩
    all_goals simp only [finite_walk_witnessed_up_steps, Finset.mem_filter, Finset.mem_univ, true_and]
    · exact ⟨by decide, 4, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 15, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 25, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 15, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 4, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 23, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 0, by unfold finite_walk_witness; decide⟩

theorem recamanBlockMatching (i : Fin 37)
    (hi : i ∈ (finite_walk_witnessed_up_steps recamanBlockU).filter (fun i => i < (36 : Fin 37))) :
    recamanBlockEligible i (recamanBlockF i) := by
  rw [recamanBlockPrevEq] at hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨by simp only [finite_walk_down_steps,Finset.mem_filter,Finset.mem_univ,true_and];
               unfold recamanBlockF recamanBlockU; decide,
      by unfold recamanBlockF; decide, by unfold recamanBlockF recamanBlockU; decide, ?_⟩
    intro s hs
    have hc := recaman_backward_block_witness_classification _ s (by decide) hs
    rcases hc with h | h | h | h | h | h | h | h
    all_goals rcases h with ⟨he, hs⟩
    all_goals try (exfalso; revert he; decide)
    all_goals subst s
    all_goals unfold recamanBlockF
    all_goals decide

theorem recamanBlockInjective :
    Set.InjOn recamanBlockF
      (((finite_walk_witnessed_up_steps recamanBlockU).filter (fun i => i < (36 : Fin 37))) : Set (Fin 37)) := by
  rw [recamanBlockPrevEq]
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp_all [recamanBlockF, Fin.ext_iff]

def recamanBlockStart (i : Fin 37) : Fin 38 :=
  if i = 18 ∨ i = 30 then 15 else if i = 34 then 23 else 33

theorem recamanBlockStartWitness (i : Fin 37) (hi : i ∈ recamanBlockS) :
    finite_walk_witness recamanBlockU (recamanBlockStart i) i := by
  simp only [recamanBlockS, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl <;>
    unfold recamanBlockStart finite_walk_witness <;> decide

theorem recamanBlockEdges (i j : Fin 37) (hi : i ∈ recamanBlockS)
    (he : recamanBlockEligible i j) :
    (i = 18 ∧ j = 15) ∨
    (i = 30 ∧ (j = 15 ∨ j = 21 ∨ j = 22 ∨ j = 23)) ∨
    (i = 34 ∧ (j = 23 ∨ j = 33)) ∨ (i = 36 ∧ j = 33) := by
  rcases he with ⟨hd,hlt,hband,hafter⟩
  have hl := hafter (recamanBlockStart i) (recamanBlockStartWitness i hi)
  simp only [recamanBlockS, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  all_goals simp only [finite_walk_down_steps,Finset.mem_filter,Finset.mem_univ,true_and] at hd
  all_goals fin_cases j
  all_goals first | decide | (exfalso; revert hd hlt hband hl; decide)

theorem recamanBlockClosed (i v : Fin 37) (hi : i ∈ recamanBlockS)
    (hv : v ∈ (finite_walk_witnessed_up_steps recamanBlockU).filter (fun i => i < (36 : Fin 37)))
    (hvi : v < i) (he : recamanBlockEligible i (recamanBlockF v)) : v ∈ recamanBlockS := by
  have hedges := recamanBlockEdges i (recamanBlockF v) hi he
  rw [recamanBlockPrevEq] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp_all [recamanBlockF,recamanBlockS]

theorem recamanBlockNoFree (i j : Fin 37) (hi : i ∈ recamanBlockS)
    (he : recamanBlockEligible i j)
    (hfree : ∀ v ∈ (finite_walk_witnessed_up_steps recamanBlockU).filter (fun i => i < (36 : Fin 37)),
      recamanBlockF v ≠ j) : False := by
  have hedges := recamanBlockEdges i j hi he
  have h18 := hfree 18 (by rw [recamanBlockPrevEq]; decide)
  have h30 := hfree 30 (by rw [recamanBlockPrevEq]; decide)
  have h31 := hfree 31 (by rw [recamanBlockPrevEq]; decide)
  have h34 := hfree 34 (by rw [recamanBlockPrevEq]; decide)
  have h35 := hfree 35 (by rw [recamanBlockPrevEq]; decide)
  have hj : j = 15 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 33 := by
    rcases hedges with h | h | h | h <;> aesop
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · exact h18 (by decide)
  · exact h35 (by decide)
  · exact h31 (by decide)
  · exact h30 (by decide)
  · exact h34 (by decide)

theorem recaman_backward_augment_false : ¬ recaman_backward_augment_property := by
  intro h
  unfold recaman_backward_augment_property at h
  have ht : (36 : Fin 37) ∈ finite_walk_witnessed_up_steps recamanBlockU := by
    simp only [finite_walk_witnessed_up_steps, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by decide, 33, by unfold finite_walk_witness; decide⟩
  have hv : ∀ i ∈ (finite_walk_witnessed_up_steps recamanBlockU).filter (fun i => i < (36 : Fin 37)),
      recamanBlockEligible i (recamanBlockF i) := recamanBlockMatching
  have hc : ∀ i ∈ recamanBlockS, ∀ v ∈ (finite_walk_witnessed_up_steps recamanBlockU).filter
      (fun i => i < (36 : Fin 37)), v < i → recamanBlockEligible i (recamanBlockF v) → v ∈ recamanBlockS :=
    fun i hi v hv hvi he => recamanBlockClosed i v hi hv hvi he
  have hsub : recamanBlockS ⊆ insert (36 : Fin 37)
      ((finite_walk_witnessed_up_steps recamanBlockU).filter (fun i => i < (36 : Fin 37))) := by
    rw [recamanBlockPrevEq]; decide
  obtain ⟨i,hi,j,he,hfree⟩ := h 37 recamanBlockU (by decide) recamanBlockWalk 36 ht
    recamanBlockF hv recamanBlockInjective recamanBlockS (by decide) hsub hc
  exact recamanBlockNoFree i j hi he hfree
