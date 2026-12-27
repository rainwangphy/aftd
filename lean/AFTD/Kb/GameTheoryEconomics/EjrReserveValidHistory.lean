import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrFutureReserve
import AFTD.Kb.GameTheoryEconomics.EjrReserveExample
import AFTD.Kb.GameTheoryEconomics.EjrReserveActiveBounds
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_reserve_valid_history

Topic: social_choice   Node: 871607aa676c

Provenance: helper lemma. Supporting work on OP-22, arXiv:2007.01795 open question 2. Fixed-target reserve criterion inspired by the greedy justified candidate rule of arXiv:2302.01989, proof of Proposition 7.

In the 18-voter example, every initial committee of candidates numbered below k for k at most four admits a reserve separately for every target from k through 18.
-/

namespace EJRReserveHistory

open Finset

private def atFive (k : ℕ) (i : Fin 18) : ℕ :=
  if ∃ j : Fin 4, k ≤ j.val ∧
      (6+2*j.val ≤ i.val ∧ i.val < 8+2*j.val ∨
       2*(j.val%3) ≤ i.val ∧ i.val < 2*(j.val%3)+2) then 2 else 0

-- On the first fourteen voters keep two units, except for those represented
-- by the first k candidates, who need only b units.
private def units (k b : ℕ) (i : Fin 18) : ℕ :=
  if i.val < 14 then
    if 6 ≤ i.val ∧ i.val < 6+2*k then b else 2
  else 0

set_option maxHeartbeats 1200000 in
private lemma totals (k : ℕ) (hk : k ≤ 4) :
    (univ.filter (fun c : Fin 18 => c.val < k)).card = k ∧
    (∑ i, atFive k i) ≤ 8*(4-k) ∧
    (∑ i, units k 0 i) = 28 - 4*k ∧
    (∑ i, units k 1 i) = 28 - 2*k ∧
    (∑ i, units k 2 i) = 28 := by
  interval_cases k <;> decide

private lemma represented (k : ℕ) (hk : k ≤ 4) (i : Fin 18)
    (hi : 6 ≤ i.val ∧ i.val < 6+2*k) :
    0 < (ejr_reserve_example i ∩ (univ.filter (fun c : Fin 18 => c.val < k))).card := by
  let c : Fin 18 := ⟨(i.val-6)/2, by omega⟩
  have ck : c.val < k := by dsimp [c]; omega
  have c4 : c.val < 4 := lt_of_lt_of_le ck hk
  apply card_pos.mpr
  refine ⟨c,mem_inter.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, ck⟩⟩⟩
  unfold ejr_reserve_example
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [if_pos c4]
  dsimp only [c]
  omega

end EJRReserveHistory

open Finset EJRReserveHistory in

theorem ejr_reserve_valid_history (k t : ℕ) (hk : k ≤ 4) (kt : k ≤ t) (ht : t ≤ 18) :
    ejr_future_reserve ejr_reserve_example (Finset.univ.filter (fun c : Fin 18 => c.val < k)) t := by
  obtain ⟨wc, f5, f6, f9, f18⟩ := totals k hk
  by_cases k0 : k = 0
  · refine ⟨2, by decide, fun _ => 2, ?_, ?_⟩
    · rw [wc, k0]
      simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      omega
    · intro l _ G _ _ i _
      exact Nat.le_add_right _ _
  by_cases early : t < 5
  · refine ⟨2, by decide, fun _ => 0, ?_, ?_⟩
    · rw [wc, sum_const_zero]
      omega
    · intro l hl G co low i hi
      exact (early.not_ge (ejr_reserve_active_bounds k t l hk ht hl G co low i hi).2.1).elim
  by_cases five : t = 5
  · refine ⟨2, by decide, atFive k, ?_, ?_⟩
    · rw [wc, five]
      omega
    · intro l hl G co low i hi
      have spoke := (ejr_reserve_active_bounds k t l hk ht hl G co low i hi).2.2.1 five
      rw [atFive, if_pos spoke]
      exact Nat.le_add_right _ _
  by_cases mid : t < 9
  · refine ⟨2, by decide, units k 0, ?_, ?_⟩
    · rw [wc, f6]
      interval_cases k <;> omega
    · intro l hl G co low i hi
      have h := ejr_reserve_active_bounds k t l hk ht hl G co low i hi
      have one := h.2.2.2.1 mid
      have outside : ¬(6 ≤ i.val ∧ i.val < 6+2*k) := by
        intro inside
        have pos := represented k hk i inside
        have few := low i hi
        omega
      rw [units, if_pos h.1, if_neg outside]
      exact Nat.le_add_right _ _
  by_cases late : t < 18
  · refine ⟨2, by decide, units k 1, ?_, ?_⟩
    · rw [wc, f9]
      interval_cases k <;> omega
    · intro l hl G co low i hi
      have h := ejr_reserve_active_bounds k t l hk ht hl G co low i hi
      have two := h.2.2.2.2 late
      rw [units, if_pos h.1]
      by_cases inside : 6 ≤ i.val ∧ i.val < 6+2*k
      · rw [if_pos inside]
        have pos := represented k hk i inside
        omega
      · rw [if_neg inside]
        exact Nat.le_add_right _ _
  refine ⟨2, by decide, units k 2, ?_, ?_⟩
  · rw [wc, f18]
    omega
  · intro l hl G co low i hi
    have h := ejr_reserve_active_bounds k t l hk ht hl G co low i hi
    rw [units, if_pos h.1, ite_self]
    exact Nat.le_add_right _ _
