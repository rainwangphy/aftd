import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanStrictUpwardDirectExchangeProperty
import AFTD.Kb.Tcs.RecamanStrictUpwardBlockWitnessClassification
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# recaman_strict_upward_direct_exchange_false

Topic: combinatorics   Node: 45efb7ab2441

Provenance: helper lemma. arXiv:2612.03291, Conjecture 7.3

A valid prior matching and backward-closed blocked set need not admit a direct lexicographic exchange to a strictly higher witness.
-/

def recamanUpBlockF (i : Fin 43) : Fin 43 :=
  if i = 24 then 21 else if i = 28 then 25 else if i = 30 then 17 else
  if i = 32 then 29 else if i = 35 then 26 else if i = 36 then 33 else
  if i = 37 then 34 else if i = 40 then 39 else 0

def recamanUpBlockEligible (i j : Fin 43) : Prop :=
  j ∈ finite_walk_down_steps recamanUpBlockU ∧ j < i ∧
  |recamanUpBlockU j.castSucc - recamanUpBlockU i.castSucc| ≤ (1 : ℤ) ∧
  ∀ s : Fin 44, finite_walk_witness recamanUpBlockU s i → s ≤ j.castSucc

def recamanUpBlockS : Finset (Fin 43) := {24,28,32,36,40,42}

theorem recamanUpBlockPrevEq :
    (finite_walk_witnessed_up_steps recamanUpBlockU).filter (fun i => i < (42 : Fin 43)) =
      {24,28,30,32,35,36,37,40} := by
  classical
  ext i
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hi,hlt⟩
    simp only [finite_walk_witnessed_up_steps, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨hup,s,hs⟩ := hi
    have hc := recaman_strict_upward_block_witness_classification i s hup hs
    rcases hc with h | h | h | h | h | h | h | h | h <;> simp_all
  · intro hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by decide⟩
    all_goals simp only [finite_walk_witnessed_up_steps, Finset.mem_filter, Finset.mem_univ, true_and]
    · exact ⟨by decide, 21, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 17, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 11, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 29, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 0, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 25, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 34, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 33, by unfold finite_walk_witness; decide⟩

theorem recamanUpBlockMatching (i : Fin 43)
    (hi : i ∈ (finite_walk_witnessed_up_steps recamanUpBlockU).filter (fun i => i < (42 : Fin 43))) :
    recamanUpBlockEligible i (recamanUpBlockF i) := by
  rw [recamanUpBlockPrevEq] at hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨by simp only [finite_walk_down_steps,Finset.mem_filter,Finset.mem_univ,true_and];
               unfold recamanUpBlockF recamanUpBlockU; decide,
      by unfold recamanUpBlockF; decide, by unfold recamanUpBlockF recamanUpBlockU; decide, ?_⟩
    intro s hs
    have hc := recaman_strict_upward_block_witness_classification _ s (by decide) hs
    rcases hc with h | h | h | h | h | h | h | h | h
    all_goals rcases h with ⟨he, hs⟩
    all_goals try (exfalso; revert he; decide)
    all_goals subst s
    all_goals unfold recamanUpBlockF
    all_goals decide

theorem recamanUpBlockInjective :
    Set.InjOn recamanUpBlockF
      (((finite_walk_witnessed_up_steps recamanUpBlockU).filter (fun i => i < (42 : Fin 43))) : Set (Fin 43)) := by
  rw [recamanUpBlockPrevEq]
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp_all [recamanUpBlockF, Fin.ext_iff]

def recamanUpBlockStart (i : Fin 43) : Fin 44 :=
  if i = 24 then 21 else if i = 28 then 17 else if i = 32 then 29 else
  if i = 36 then 25 else if i = 40 then 33 else 39

theorem recamanUpBlockStartWitness (i : Fin 43) (hi : i ∈ recamanUpBlockS) :
    finite_walk_witness recamanUpBlockU (recamanUpBlockStart i) i := by
  simp only [recamanUpBlockS, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold recamanUpBlockStart finite_walk_witness <;> decide

theorem recamanUpBlockEdges (i j : Fin 43) (hi : i ∈ recamanUpBlockS)
    (he : recamanUpBlockEligible i j) :
    (i = 24 ∧ j = 21) ∨
    (i = 28 ∧ (j = 17 ∨ j = 21 ∨ j = 25 ∨ j = 26)) ∨
    (i = 32 ∧ j = 29) ∨
    (i = 36 ∧ (j = 25 ∨ j = 29 ∨ j = 33 ∨ j = 34)) ∨
    (i = 40 ∧ (j = 33 ∨ j = 39)) ∨ (i = 42 ∧ j = 39) := by
  rcases he with ⟨hd,hlt,hband,hafter⟩
  have hl := hafter (recamanUpBlockStart i) (recamanUpBlockStartWitness i hi)
  simp only [recamanUpBlockS, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [finite_walk_down_steps,Finset.mem_filter,Finset.mem_univ,true_and] at hd
  all_goals fin_cases j
  all_goals first | decide | (exfalso; revert hd hlt hband hl; decide)

theorem recamanUpBlockClosed (i v : Fin 43) (hi : i ∈ recamanUpBlockS)
    (hv : v ∈ (finite_walk_witnessed_up_steps recamanUpBlockU).filter (fun i => i < (42 : Fin 43)))
    (hvi : v < i) (he : recamanUpBlockEligible i (recamanUpBlockF v)) : v ∈ recamanUpBlockS := by
  have hedges := recamanUpBlockEdges i (recamanUpBlockF v) hi he
  rw [recamanUpBlockPrevEq] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp_all [recamanUpBlockF,recamanUpBlockS]

theorem recamanUpBlockAllMatched (i j : Fin 43) (hi : i ∈ recamanUpBlockS)
    (he : recamanUpBlockEligible i j) :
    ∃ v ∈ (finite_walk_witnessed_up_steps recamanUpBlockU).filter (fun i => i < (42 : Fin 43)),
      recamanUpBlockF v = j := by
  have hedges := recamanUpBlockEdges i j hi he
  have hj : j = 17 ∨ j = 21 ∨ j = 25 ∨ j = 26 ∨ j = 29 ∨ j = 33 ∨ j = 34 ∨ j = 39 := by
    rcases hedges with h | h | h | h | h | h <;> aesop
  rw [recamanUpBlockPrevEq]
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨30, by decide, by decide⟩
  · exact ⟨24, by decide, by decide⟩
  · exact ⟨28, by decide, by decide⟩
  · exact ⟨35, by decide, by decide⟩
  · exact ⟨32, by decide, by decide⟩
  · exact ⟨36, by decide, by decide⟩
  · exact ⟨37, by decide, by decide⟩
  · exact ⟨40, by decide, by decide⟩

theorem recamanUpBlockNoRisingEdge (a b : Fin 43) (ha : a ∈ recamanUpBlockS)
    (hb : b ∈ (finite_walk_witnessed_up_steps recamanUpBlockU).filter (fun i => i < (42 : Fin 43)))
    (hab : a < b) (hheight : recamanUpBlockU a.castSucc < recamanUpBlockU b.castSucc)
    (hless : recamanUpBlockF b < recamanUpBlockF a) (he : recamanUpBlockEligible a (recamanUpBlockF b)) : False := by
  have hedges := recamanUpBlockEdges a (recamanUpBlockF b) ha he
  rw [recamanUpBlockPrevEq] at hb
  simp only [recamanUpBlockS, Finset.mem_insert, Finset.mem_singleton] at ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp_all [recamanUpBlockF,recamanUpBlockU]

theorem recaman_strict_upward_direct_exchange_false : ¬ recaman_strict_upward_direct_exchange_property := by
  intro h
  unfold recaman_strict_upward_direct_exchange_property at h
  have ht : (42 : Fin 43) ∈ finite_walk_witnessed_up_steps recamanUpBlockU := by
    simp only [finite_walk_witnessed_up_steps, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by decide, 39, by unfold finite_walk_witness; decide⟩
  have hsub : recamanUpBlockS ⊆ insert (42 : Fin 43)
      ((finite_walk_witnessed_up_steps recamanUpBlockU).filter (fun i => i < (42 : Fin 43))) := by
    rw [recamanUpBlockPrevEq]; decide
  obtain ⟨a,ha,hap,b,hbp,hab,hheight,hless,he,j,hj,hfree⟩ :=
    h 43 recamanUpBlockU (by decide) recamanUpBlockWalk 42 ht
      recamanUpBlockF recamanUpBlockMatching recamanUpBlockInjective recamanUpBlockS
      (by decide) hsub
      (fun i hi v hv hvi he => recamanUpBlockClosed i v hi hv hvi he)
      (fun i hi j he => recamanUpBlockAllMatched i j hi he)
  exact recamanUpBlockNoRisingEdge a b ha hbp hab hheight hless he
