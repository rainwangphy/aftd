import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicOptimalCountNoIslandOfBlockUniform

/-!
# cycle_power_dyadic_optimal_count_no_middle_island_of_block_neighbourhood

Topic: combinatorics   Node: c7babefe6264

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there). Conditional reduction of that statement to two statements about class models (RT-1, 2026-12-02).

Conditional proof of the island exclusion for every exponent j+3 ≥ 4, with D = 2^(j+3), g = 2^j. Hypothesis (hBlk): without a count, for every j ≥ 1, in every tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+3, an island class [0, g) ∪ [3g, 5g) ∪ [7g, D) rooted at p forces every root r within 7g of p with g dividing r - p to carry a union of whole g-blocks (the statement of cycle_power_dyadic_middle_island_block_neighbourhood). Conclusion: in a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+3 (j ≥ 1) with j+4 classes at every vertex, no class is the island.
-/

theorem cycle_power_dyadic_optimal_count_no_middle_island_of_block_neighbourhood
    (hBlk : ∀ j : ℕ, 1 ≤ j → ∀ (x : ℤ → ℕ → Bool),
      (∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
        (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat)) →
      (∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
        (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1) →
      (∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
        ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
          x (v-(a : ℤ)) (a+d) = true) →
      ∀ p : ℤ, (∀ b < 2^(j+3), x p b =
        (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) →
      (∀ r : ℤ, p - 7*2^j ≤ r → r ≤ p + 7*2^j → (r - p) % 2^j = 0 →
        ∀ a < 2^(j+3), x r a = x r (2^j * (a / 2^j))))
    (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (hcount : ∀ v : ℤ, (Finset.range (2^(j+3))).sum (fun a =>
      (x (v-(a : ℤ)) a).toNat) = (j+3)+1) :
    ∀ p : ℤ, ¬ ∀ b < 2^(j+3), x p b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b)) := by
  intro p hI
  exact cycle_power_dyadic_optimal_count_no_island_of_block_uniform j hj x htight hexact hcover hcount p
    (hBlk j hj x htight hexact hcover p hI) hI
