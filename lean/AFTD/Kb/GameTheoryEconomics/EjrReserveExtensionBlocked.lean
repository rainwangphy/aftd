import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrFutureReserve
import AFTD.Kb.GameTheoryEconomics.EjrReserveExample
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_reserve_extension_blocked

Topic: social_choice   Node: 21da0bd828db

Provenance: helper lemma. Supporting work on OP-22, arXiv:2007.01795 open question 2. Fixed-target reserve criterion inspired by the greedy justified candidate rule of arXiv:2302.01989, proof of Proposition 7.

In the 18-voter example adding any candidate with index at least four to the first four candidates fails the simultaneous reserve condition for the remaining targets five through eighteen.
-/

namespace EJRReserveBlock

open Finset

private def triples : Fin 6 → Finset (Fin 18) :=
  ![{3,4,5}, {2,3,4}, {1,4,5}, {0,1,4}, {1,2,3}, {0,1,2}]

private def arms : Fin 4 → Finset (Fin 18) :=
  ![{0,1,6,7}, {2,3,8,9}, {4,5,10,11}, {0,1,12,13}]

private def missing (c : Fin 18) : Finset (Fin 18) :=
  (Iio (6 : Fin 18)).filter fun i => c ∉ ejr_reserve_example i

private def old : Finset (Fin 18) := Iio (⟨4, by decide⟩ : Fin 18)

private theorem size (c : Fin 18) (hc : 4 ≤ c.val) : (insert c old).card = 5 := by
  have h : c ∉ old := fun e => hc.not_gt (Fin.lt_def.mp (mem_Iio.mp e))
  exact (card_insert_of_notMem h).trans (by decide)

set_option maxHeartbeats 1500000 in
private theorem triple_cohesive (j : Fin 6) :
    is_ejr_cohesive_group ejr_reserve_example 6 1 (triples j) := by
  refine ⟨by fin_cases j <;> decide, ?_⟩
  let x : Fin 18 := ⟨12+j.val, by omega⟩
  have h : ∀ i ∈ triples j, x ∈ ejr_reserve_example i := by
    unfold x
    fin_cases j <;> decide
  exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, h⟩⟩

set_option maxHeartbeats 1500000 in
private theorem arm_cohesive (j : Fin 4) :
    is_ejr_cohesive_group ejr_reserve_example 9 2 (arms j) := by
  refine ⟨by fin_cases j <;> decide, ?_⟩
  let P : Finset (Fin 18) := {⟨4+2*j.val, by omega⟩, ⟨5+2*j.val, by omega⟩}
  have hP : P.card = 2 := by unfold P; fin_cases j <;> decide
  have h : ∀ x ∈ P, ∀ i ∈ arms j, x ∈ ejr_reserve_example i := by
    unfold P
    fin_cases j <;> decide
  exact hP.symm.le.trans (card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, h x hx⟩)

private theorem covered :
    ∀ i ∈ Iio (14 : Fin 18), ∃ j : Fin 4, i ∈ arms j := by decide

private def leftTriple (c : Fin 18) : Fin 6 := ⟨2*(((c.val-4)/2)%3), by omega⟩

private def rightTriple (c : Fin 18) : Fin 6 := ⟨2*(((c.val-4)/2)%3)+1, by omega⟩

set_option maxHeartbeats 2000000 in
private theorem forArms (c : Fin 18) (hc : 4 ≤ c.val) (hc' : c.val < 12) :
    (missing c).card = 4 ∧ ∃ a b : Fin 6, missing c = triples a ∪ triples b := by
  suffices (missing c).card = 4 ∧ missing c = triples (leftTriple c) ∪ triples (rightTriple c) from
    ⟨this.1, leftTriple c, rightTriple c, this.2⟩
  revert hc hc'
  fin_cases c <;> decide

set_option maxHeartbeats 1500000 in
private theorem forTriples (c : Fin 18) (hc : 12 ≤ c.val) : (missing c).card = 3 := by
  revert hc
  fin_cases c <;> decide

set_option maxHeartbeats 1500000 in
private theorem usage (i : Fin 18) : (ejr_reserve_example i ∩ old).card =
    if 6 ≤ i.val ∧ i.val < 14 then 1 else 0 := by
  fin_cases i <;> decide

private theorem zero (c i : Fin 18) (hi : i ∈ missing c) :
    (ejr_reserve_example i ∩ insert c old).card = 0 := by
  obtain ⟨h, hn⟩ := mem_filter.mp hi
  have hi' : i.val < 6 := Fin.lt_def.mp (mem_Iio.mp h)
  rw [inter_insert_of_notMem hn, usage, if_neg (by omega)]

private theorem low (c : Fin 18) (hc : 12 ≤ c.val) (i : Fin 18) :
    (ejr_reserve_example i ∩ insert c old).card < 2 := by
  by_cases hi : c ∈ ejr_reserve_example i
  · have small : i.val < 6 := by
      have hw := (mem_filter.mp hi).2
      rw [if_neg (by omega), if_neg (by omega)] at hw
      exact hw.1
    rw [inter_insert_of_mem hi]
    have h := card_insert_le c (ejr_reserve_example i ∩ old)
    rw [usage, if_neg (by omega)] at h
    omega
  · rw [inter_insert_of_notMem hi, usage]
    split <;> omega

end EJRReserveBlock

open Finset EJRReserveBlock in

theorem ejr_reserve_extension_blocked (c : Fin 18) (hc : 4 ≤ c.val) :
    ¬ (∀ t : ℕ, 5 ≤ t → t ≤ 18 →
      ejr_future_reserve ejr_reserve_example (insert c (Finset.Iio (⟨4, by decide⟩ : Fin 18))) t) := by
  change ¬ (∀ t : ℕ, 5 ≤ t → t ≤ 18 →
    ejr_future_reserve ejr_reserve_example (insert c old) t)
  intro h
  by_cases he : c.val < 12
  · obtain ⟨D, hD, q, cap, pay⟩ := h 6 (by decide) (by decide)
    rw [EJRReserveBlock.size c hc] at cap
    obtain ⟨four, a, b, cover⟩ := EJRReserveBlock.forArms c hc he
    have owe (i : Fin 18) (hi : i ∈ missing c) : D ≤ q i := by
      obtain ⟨j, hj, sub⟩ : ∃ j : Fin 6, i ∈ triples j ∧ triples j ⊆ missing c := by
        rw [cover] at hi ⊢
        rcases mem_union.mp hi with ha | hb
        · exact ⟨a, ha, subset_union_left⟩
        · exact ⟨b, hb, subset_union_right⟩
      have p := pay 1 le_rfl (triples j) (triple_cohesive j)
        (fun v hv => by rw [EJRReserveBlock.zero c v (sub hv)]; decide) i hj
      rw [EJRReserveBlock.zero c i hi, zero_mul] at p
      omega
    have lb : 4 * D ≤ ∑ i, q i := by
      calc
        _ = ∑ _i ∈ missing c, D := by rw [sum_const, four, smul_eq_mul]
        _ ≤ ∑ i ∈ missing c, q i := sum_le_sum owe
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    omega
  · have hc' : 12 ≤ c.val := by omega
    obtain ⟨D, hD, q, cap, pay⟩ := h 9 (by decide) (by decide)
    rw [EJRReserveBlock.size c hc] at cap
    have owe (i : Fin 18) (hi : i ∈ Iio (14 : Fin 18)) :
        D + (if i ∈ missing c then D else 0) ≤ 2 * q i := by
      obtain ⟨j, hj⟩ := covered i hi
      have p := pay 2 (by decide) (arms j) (arm_cohesive j) (fun v _ => low c hc' v) i hj
      by_cases hmiss : i ∈ missing c
      · rw [if_pos hmiss]
        rw [EJRReserveBlock.zero c i hmiss, zero_mul] at p
        omega
      · have u := Nat.mul_le_mul_right D (show
            (ejr_reserve_example i ∩ insert c old).card ≤ 1 from Nat.le_of_lt_succ (low c hc' i))
        rw [one_mul] at u
        rw [if_neg hmiss]
        omega
    have sub : missing c ⊆ Iio (14 : Fin 18) := by
      intro i hi
      exact mem_Iio.mpr (lt_trans (mem_Iio.mp (mem_filter.mp hi).1) (by decide : (6 : Fin 18) < 14))
    have count := sum_le_sum owe
    rw [sum_add_distrib, ← sum_filter, filter_mem_eq_of_subset sub, sum_const, sum_const,
      EJRReserveBlock.forTriples c hc', show (Iio (14 : Fin 18)).card = 14 by decide,
      smul_eq_mul, smul_eq_mul, ← mul_sum] at count
    have le : ∑ i ∈ Iio (14 : Fin 18), q i ≤ ∑ i, q i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    omega
