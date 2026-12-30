import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrSeedAnchorDeficit

/-!
# ejr_seed_loan_gap

Topic: social_choice   Node: 0eb93ab3438c

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. Experiment 95015, testing the rounding of dual loads for ejr_prepaid_seed_alternative. This concerns the array calculation. It leaves the unrestricted alternative open.

At quota 18568, on four copies of the anchor system, saturating every seed column requires more than the allowed 13926 units of subsidy, even if all balances can reach their zero-price caps.
-/

open Finset

theorem ejr_seed_loan_gap
    (b : Fin 4 → Fin 3 → ℕ) (c : Fin 4 → Fin 18 → ℕ)
    (hb : ∀ r, 3 ≤ ∑ i, b r i) (hc : ∀ r, 9 ≤ ∑ j, c r j) :
    4*(3*(3*18564+4*4646)) + 13926 <
      ∑ r, (18568*((∑ i, b r i)+(∑ j, c r j)) +
        ∑ i, ∑ J ∈ (univ : Finset (Fin 18)).powersetCard 6,
          (3 - b r i - ∑ j ∈ J, c r j)) := by
  have low (r : Fin 4) (_ : r ∈ univ) :
      18568*12+3906 ≤ 18568*((∑ i, b r i)+(∑ j, c r j)) +
        ∑ i, ∑ J ∈ (univ : Finset (Fin 18)).powersetCard 6,
          (3 - b r i - ∑ j ∈ J, c r j) := by
    have x := hb r
    have y := hc r
    by_cases big : 13 ≤ (∑ i, b r i)+(∑ j, c r j)
    · omega
    exact Nat.add_le_add (by omega) (ejr_seed_anchor_deficit (b r) (c r) (by omega) (by omega))
  have z := sum_le_sum low
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at z
  exact lt_of_lt_of_le (by decide) z
