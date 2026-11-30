import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphEquivalenceCoveringNumberCyclePowerTwoPowEvenNotDvdOfMiddleIsland
import AFTD.Kb.Tcs.CyclePowerDyadicOptimalCountNoMiddleIslandOfDyadicNeighbourhood
import AFTD.Kb.Tcs.CyclePowerThreeLocalModelNoIsland
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.SimpleGraphEquivalenceCoveringNumber
import AFTD.Kb.Tcs.SimpleGraphCyclePower

/-!
# simple_graph_equivalence_covering_number_cycle_power_two_pow_even_not_dvd_of_dyadic_neighbourhood

Topic: combinatorics   Node: 372c34b09c00

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there). Conditional reduction of that statement to two count-free class-model statements and one compression statement, without the regular-continuation leaves.

Conditional reduction of OP-205. With D = 2^(j+3), g = 2^j, suppose (hfull), without a vertex count and for j ≥ 3: in every tight, exactly dyadically covered, fully covered integer Boolean class model, a class with an offset in [D/4, 3D/4) contains [0, D/4) and [3D/4, D) completely or is the island [0, g) ∪ [3g, 5g) ∪ [7g, D); (hN), without a count and for j ≥ 1: an island class rooted at p forces the canonical 2-adic shapes on every root within 7g of p (two end blocks of width 2^v when r - p has 2-adic valuation v < j, whole g-blocks when g divides r - p); (hC): in such a model with j+4 classes at every vertex, those shapes make y(q, b) = x(p + g q, g b) a local exponent-3 model (tight for |q| ≤ 7, exact for -1 ≤ v ≤ 5, covered for v ≤ 5 and v + d ≥ 1, four classes per vertex for 1 ≤ v ≤ 5). Then eq(C_n^k) = m+2 for k+1 = 2^m, m ≥ 1, n even, n ≥ max(2k+2, k²(k+2)), (k+1) not dividing n.
-/

theorem simple_graph_equivalence_covering_number_cycle_power_two_pow_even_not_dvd_of_dyadic_neighbourhood
    (hfull : ∀ j : ℕ, 3 ≤ j → ∀ (x : ℤ → ℕ → Bool),
      (∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
        (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat)) →
      (∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
        (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1) →
      (∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
        ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
          x (v-(a : ℤ)) (a+d) = true) →
      ∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) → x p a = true →
        (∀ i < 2^(j+1), x p i = true ∧ x p (i + 3*2^(j+1)) = true) ∨
        (∀ b < 2^(j+3), x p b =
          (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))))
    (hN : ∀ j : ℕ, 1 ≤ j → ∀ (x : ℤ → ℕ → Bool),
      (∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
        (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat)) →
      (∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
        (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1) →
      (∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
        ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
          x (v-(a : ℤ)) (a+d) = true) →
      ∀ p : ℤ, (∀ b < 2^(j+3), x p b =
        (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) →
      (∀ v < j, ∀ r : ℤ, p - 7*2^j ≤ r → r ≤ p + 7*2^j → (r - p) % 2^(v+1) = 2^v →
        ∀ a < 2^(j+3), x r a = (decide (a < 2^v) || decide (2^(j+3) - 2^v ≤ a))) ∧
      (∀ r : ℤ, p - 7*2^j ≤ r → r ≤ p + 7*2^j → (r - p) % 2^j = 0 →
        ∀ a < 2^(j+3), x r a = x r (2^j * (a / 2^j))))
    (hC : ∀ j : ℕ, 1 ≤ j → ∀ (x : ℤ → ℕ → Bool),
      (∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
        (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat)) →
      (∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
        (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1) →
      (∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
        ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
          x (v-(a : ℤ)) (a+d) = true) →
      (∀ v : ℤ, (Finset.range (2^(j+3))).sum (fun a =>
        (x (v-(a : ℤ)) a).toNat) = (j+3)+1) →
      ∀ p : ℤ,
      (∀ v < j, ∀ r : ℤ, p - 7*2^j ≤ r → r ≤ p + 7*2^j → (r - p) % 2^(v+1) = 2^v →
        ∀ a < 2^(j+3), x r a = (decide (a < 2^v) || decide (2^(j+3) - 2^v ≤ a))) →
      (∀ r : ℤ, p - 7*2^j ≤ r → r ≤ p + 7*2^j → (r - p) % 2^j = 0 →
        ∀ a < 2^(j+3), x r a = x r (2^j * (a / 2^j))) →
      ∀ y : ℤ → ℕ → Bool, (∀ q b, y q b = x (p + 2^j * q) (2^j * b)) →
      (∀ q : ℤ, -7 ≤ q → q ≤ 7 → cycle_power_dyadic_class_weight 3 (y q) =
        (Finset.range 8).sum (fun a => (y q a).toNat)) ∧
      (∀ i < 3, ∀ v : ℤ, -1 ≤ v → v ≤ 5 → (Finset.range (2^i)).sum (fun a =>
        (y (v-(a : ℤ)) a && y (v-(a : ℤ)) (a+8-2^i)).toNat) = 1) ∧
      (∀ d : ℕ, 1 ≤ d → d < 8 → ∀ v : ℤ, 1 ≤ v + d → v ≤ 5 →
        ∃ a : ℕ, a < 8-d ∧ y (v-(a : ℤ)) a = true ∧ y (v-(a : ℤ)) (a+d) = true) ∧
      (∀ v : ℤ, 1 ≤ v → v ≤ 5 →
        (Finset.range 8).sum (fun a => (y (v-(a : ℤ)) a).toNat) = 4))
    (k m n : ℕ) (hm : 1 ≤ m) (hkm : k + 1 = 2 ^ m)
    (hn : max (2 * k + 2) (k ^ 2 * (k + 2)) ≤ n) (hev : Even n) (hnd : ¬ (k + 1) ∣ n) :
    simple_graph_equivalence_covering_number (simple_graph_cycle_power n k) = m + 2 := simple_graph_equivalence_covering_number_cycle_power_two_pow_even_not_dvd_of_middle_island hfull
    (fun j hj x htight hexact hcover hcount =>
      cycle_power_dyadic_optimal_count_no_middle_island_of_dyadic_neighbourhood hN hC
        cycle_power_three_local_model_no_island j (by omega) x htight hexact hcover hcount)
    k m n hm hkm hn hev hnd
