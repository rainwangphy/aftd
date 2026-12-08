import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanHigherDirectRepairProperty
import AFTD.Kb.Tcs.RecamanDirectCounterClass0
import AFTD.Kb.Tcs.RecamanDirectCounterClass20
import AFTD.Kb.Tcs.RecamanDirectCounterClass40
import AFTD.Kb.Tcs.RecamanDirectCounterClass60
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.RecamanDirectCounterU
import AFTD.Kb.Tcs.RecamanDirectCounterWalk

/-!
# recaman_higher_direct_repair_false

Topic: combinatorics   Node: b766b0fc2773

Provenance: helper lemma. arXiv:2612.03291, Conjecture 7.3

Some blocked prior matching has no direct repair through a strictly higher later witness.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 0

lemma in1697DirectClass (i : Fin 75) (s : Fin 76)
    (hup : recaman_direct_counter_u i.succ = recaman_direct_counter_u i.castSucc + 1)
    (hw : finite_walk_witness recaman_direct_counter_u s i) : (i = 21 ∧ s = 14) ∨ (i = 21 ∧ s = 18) ∨ (i = 35 ∧ s = 32) ∨ (i = 43 ∧ s = 36) ∨ (i = 43 ∧ s = 40) ∨ (i = 46 ∧ s = 39) ∨ (i = 55 ∧ s = 28) ∨ (i = 56 ∧ s = 53) ∨ (i = 60 ∧ s = 49) ∨ (i = 62 ∧ s = 15) ∨ (i = 63 ∧ s = 0) ∨ (i = 64 ∧ s = 61) ∨ (i = 67 ∧ s = 44) ∨ (i = 68 ∧ s = 57) ∨ (i = 69 ∧ s = 66) ∨ (i = 72 ∧ s = 65) ∨ (i = 74 ∧ s = 71) := by
  by_cases hb0 : (i : ℕ) < 20
  · have hc := recaman_direct_counter_class0 i s (by omega) (by omega) hup hw
    exact False.elim hc
  ·
    by_cases hb1 : (i : ℕ) < 40
    · have hc := recaman_direct_counter_class20 i s (by omega) (by omega) hup hw
      rcases hc with h | h | h <;> simp_all
    ·
      by_cases hb2 : (i : ℕ) < 60
      · have hc := recaman_direct_counter_class40 i s (by omega) (by omega) hup hw
        rcases hc with h | h | h | h | h <;> simp_all
      ·
        have hc := recaman_direct_counter_class60 i s (by omega) (by omega) hup hw
        rcases hc with h | h | h | h | h | h | h | h | h <;> simp_all

def in1697DirectF (i : Fin 75) : Fin 75 := if i = 21 then 18 else if i = 35 then 32 else if i = 43 then 40 else if i = 46 then 45 else if i = 55 then 48 else if i = 56 then 53 else if i = 60 then 57 else if i = 62 then 49 else if i = 63 then 47 else if i = 64 then 61 else if i = 67 then 58 else if i = 68 then 65 else if i = 69 then 66 else if i = 72 then 71 else 0
def in1697DirectEligible (i j : Fin 75) : Prop :=
  j ∈ finite_walk_down_steps recaman_direct_counter_u ∧ j < i ∧
  |recaman_direct_counter_u j.castSucc - recaman_direct_counter_u i.castSucc| ≤ (1 : ℤ) ∧
  ∀ s : Fin 76, finite_walk_witness recaman_direct_counter_u s i → s ≤ j.castSucc
def in1697DirectS : Finset (Fin 75) := {56,60,64,68,72,74}

lemma in1697DirectPrevEq :
    (finite_walk_witnessed_up_steps recaman_direct_counter_u).filter (fun i => i < (74 : Fin 75)) =
      {21,35,43,46,55,56,60,62,63,64,67,68,69,72} := by
  classical
  ext i
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hi,hlt⟩
    simp only [finite_walk_witnessed_up_steps, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨hup,s,hs⟩ := hi
    have hc := in1697DirectClass i s hup hs
    rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp_all
  · intro hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by decide⟩
    all_goals simp only [finite_walk_witnessed_up_steps, Finset.mem_filter, Finset.mem_univ, true_and]
    · exact ⟨by decide, 18, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 32, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 40, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 39, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 28, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 53, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 49, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 15, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 0, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 61, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 44, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 57, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 66, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 65, by unfold finite_walk_witness; decide⟩

lemma in1697DirectMatching (i : Fin 75)
    (hi : i ∈ (finite_walk_witnessed_up_steps recaman_direct_counter_u).filter (fun i => i < (74 : Fin 75))) :
    in1697DirectEligible i (in1697DirectF i) := by
  rw [in1697DirectPrevEq] at hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨by simp only [finite_walk_down_steps,Finset.mem_filter,Finset.mem_univ,true_and];
               unfold in1697DirectF recaman_direct_counter_u; decide,
      by unfold in1697DirectF; decide, by unfold in1697DirectF recaman_direct_counter_u; decide, ?_⟩
    intro s hs
    have hc := in1697DirectClass _ s (by decide) hs
    rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals rcases h with ⟨he, hs⟩
    all_goals try (exfalso; revert he; decide)
    all_goals subst s
    all_goals unfold in1697DirectF
    all_goals decide

lemma in1697DirectInjective :
    Set.InjOn in1697DirectF
      (((finite_walk_witnessed_up_steps recaman_direct_counter_u).filter (fun i => i < (74 : Fin 75))) : Set (Fin 75)) := by
  rw [in1697DirectPrevEq]
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp_all [in1697DirectF, Fin.ext_iff]

def in1697DirectStart (i : Fin 75) : Fin 76 := if i = 56 then 53 else if i = 60 then 49 else if i = 64 then 61 else if i = 68 then 57 else if i = 72 then 65 else 71
lemma in1697DirectStartWitness (i : Fin 75) (hi : i ∈ in1697DirectS) :
    finite_walk_witness recaman_direct_counter_u (in1697DirectStart i) i := by
  simp only [in1697DirectS, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold in1697DirectStart finite_walk_witness <;> decide

lemma in1697DirectEdges (i j : Fin 75) (hi : i ∈ in1697DirectS)
    (he : in1697DirectEligible i j) : (i = 56 ∧ (j = 53)) ∨ (i = 60 ∧ (j = 49 ∨ j = 53 ∨ j = 57 ∨ j = 58)) ∨ (i = 64 ∧ (j = 61)) ∨ (i = 68 ∧ (j = 57 ∨ j = 61 ∨ j = 65 ∨ j = 66)) ∨ (i = 72 ∧ (j = 65 ∨ j = 71)) ∨ (i = 74 ∧ (j = 71)) := by
  rcases he with ⟨hd,hlt,hband,hafter⟩
  have hl := hafter (in1697DirectStart i) (in1697DirectStartWitness i hi)
  simp only [in1697DirectS, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [finite_walk_down_steps,Finset.mem_filter,Finset.mem_univ,true_and] at hd
  all_goals fin_cases j
  all_goals first | decide | (exfalso; revert hd hlt hband hl; decide)

lemma in1697DirectClosed (i v : Fin 75) (hi : i ∈ in1697DirectS)
    (hv : v ∈ (finite_walk_witnessed_up_steps recaman_direct_counter_u).filter (fun i => i < (74 : Fin 75)))
    (hvi : v < i) (he : in1697DirectEligible i (in1697DirectF v)) : v ∈ in1697DirectS := by
  have hedges := in1697DirectEdges i (in1697DirectF v) hi he
  rw [in1697DirectPrevEq] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp_all [in1697DirectF,in1697DirectS]

lemma in1697DirectBlocked (i j : Fin 75) (hi : i ∈ in1697DirectS)
    (he : in1697DirectEligible i j) :
    ∃ v ∈ (finite_walk_witnessed_up_steps recaman_direct_counter_u).filter (fun i => i < (74 : Fin 75)), in1697DirectF v = j := by
  have hedges := in1697DirectEdges i j hi he
  rw [in1697DirectPrevEq]
  have hj : j = 49 ∨ j = 53 ∨ j = 57 ∨ j = 58 ∨ j = 61 ∨ j = 65 ∨ j = 66 ∨ j = 71 := by
    rcases hedges with h | h | h | h | h | h <;> aesop
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ⟨62, by decide, by decide⟩ | exact ⟨56, by decide, by decide⟩ | exact ⟨60, by decide, by decide⟩ | exact ⟨67, by decide, by decide⟩ | exact ⟨64, by decide, by decide⟩ | exact ⟨68, by decide, by decide⟩ | exact ⟨69, by decide, by decide⟩ | exact ⟨72, by decide, by decide⟩

lemma in1697DirectHigher (a b : Fin 75) (ha : a ∈ in1697DirectS)
    (hb : b ∈ (finite_walk_witnessed_up_steps recaman_direct_counter_u).filter (fun i => i < (74 : Fin 75)))
    (hab : a < b) (height : recaman_direct_counter_u a.castSucc < recaman_direct_counter_u b.castSucc)
    (he : in1697DirectEligible a (in1697DirectF b)) : b = 67 ∨ b = 69 := by
  have hedges := in1697DirectEdges a (in1697DirectF b) ha he
  simp only [in1697DirectS,Finset.mem_insert,Finset.mem_singleton] at ha
  rw [in1697DirectPrevEq] at hb
  simp only [Finset.mem_insert,Finset.mem_singleton] at hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp_all [in1697DirectF,recaman_direct_counter_u,Fin.ext_iff]

lemma in1697DirectHigherRow67 (j : Fin 75) (he : in1697DirectEligible 67 j) : j = 45 ∨ j = 47 ∨ j = 48 ∨ j = 57 ∨ j = 58 ∨ j = 61 ∨ j = 66 := by
  rcases he with ⟨hd,hlt,hband,hafter⟩
  have hs : finite_walk_witness recaman_direct_counter_u 44 (67 : Fin 75) := by unfold finite_walk_witness; decide
  have hl := hafter 44 hs
  simp only [finite_walk_down_steps,Finset.mem_filter,Finset.mem_univ,true_and] at hd
  fin_cases j
  all_goals first | decide | (exfalso; revert hd hlt hband hl; decide)

lemma in1697DirectHigherRow69 (j : Fin 75) (he : in1697DirectEligible 69 j) : j = 66 := by
  rcases he with ⟨hd,hlt,hband,hafter⟩
  have hs : finite_walk_witness recaman_direct_counter_u 66 (69 : Fin 75) := by unfold finite_walk_witness; decide
  have hl := hafter 66 hs
  simp only [finite_walk_down_steps,Finset.mem_filter,Finset.mem_univ,true_and] at hd
  fin_cases j
  all_goals first | decide | (exfalso; revert hd hlt hband hl; decide)

lemma in1697DirectNoFree (b j : Fin 75) (hb : b = 67 ∨ b = 69)
    (he : in1697DirectEligible b j) :
    ∃ v ∈ (finite_walk_witnessed_up_steps recaman_direct_counter_u).filter (fun i => i < (74 : Fin 75)), in1697DirectF v = j := by
  have hj : j = 45 ∨ j = 47 ∨ j = 48 ∨ j = 57 ∨ j = 58 ∨ j = 61 ∨ j = 66 := by
    rcases hb with rfl | rfl
    · have hrow := in1697DirectHigherRow67 j he; rcases hrow with h | h | h | h | h | h | h <;> simp_all
    · have hrow := in1697DirectHigherRow69 j he; rcases hrow with h <;> simp_all
  rw [in1697DirectPrevEq]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ⟨46, by decide, by decide⟩ | exact ⟨63, by decide, by decide⟩ | exact ⟨55, by decide, by decide⟩ | exact ⟨60, by decide, by decide⟩ | exact ⟨67, by decide, by decide⟩ | exact ⟨64, by decide, by decide⟩ | exact ⟨69, by decide, by decide⟩

theorem recaman_higher_direct_repair_false : ¬ recaman_higher_direct_repair_property := by
  set_option maxRecDepth 8192 in
    set_option maxHeartbeats 0 in
      classical
      intro h
      unfold recaman_higher_direct_repair_property at h
      have ht : (74 : Fin 75) ∈ finite_walk_witnessed_up_steps recaman_direct_counter_u := by
        simp only [finite_walk_witnessed_up_steps, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by decide, 71, by unfold finite_walk_witness; decide⟩
      have hsub : in1697DirectS ⊆ insert (74 : Fin 75)
          ((finite_walk_witnessed_up_steps recaman_direct_counter_u).filter (fun i => i < (74 : Fin 75))) := by
        rw [in1697DirectPrevEq]; decide
      obtain ⟨a,ha,hap,b,hbp,hab,hheight,he,j,hej,hfree⟩ := h 75 recaman_direct_counter_u (by decide) recaman_direct_counter_walk 74 ht
        in1697DirectF in1697DirectMatching in1697DirectInjective in1697DirectS (by decide) hsub
          (fun i hi v hv hvi he => in1697DirectClosed i v hi hv hvi he)
          (fun i hi j he => in1697DirectBlocked i j hi he)
      have hb := in1697DirectHigher a b ha hbp hab hheight he
      obtain ⟨v,hv,hfj⟩ := in1697DirectNoFree b j hb hej
      exact hfree v hv hfj
