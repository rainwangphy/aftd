import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterFullOrIslandOfInnerFoldInduction
import AFTD.Kb.Tcs.SimpleGraphEquivalenceCoveringNumberCyclePowerTwoPowEvenNotDvdOfOuterFull
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.SimpleGraphEquivalenceCoveringNumber
import AFTD.Kb.Tcs.SimpleGraphCyclePower

/-!
# simple_graph_equivalence_covering_number_cycle_power_two_pow_even_not_dvd_of_inner_fold_ladder

Topic: combinatorics   Node: 5b3758a4fb4e

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there). Conditional reduction of that statement to statements about class models (RT-1, 2026-12-05); no claim about the open problem itself.

Conditional reduction of OP-205. Under the three hypotheses hinner, hbase, hstep of cycle_power_dyadic_middle_offset_outer_full_or_island_of_inner_fold_induction (inner half of outer-fullness at every exponent, the base case at exponent 3, the fold induction step), for k + 1 = 2^m with m ≥ 1 and every even n ≥ max(2k + 2, k²(k + 2)) not divisible by k + 1, the equivalence covering number of the k-th power of the n-cycle is m + 2.
-/

theorem simple_graph_equivalence_covering_number_cycle_power_two_pow_even_not_dvd_of_inner_fold_ladder
    (hinner : ∀ (j : ℕ) (x : ℤ → ℕ → Bool),
      (∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
        (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat)) →
      (∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
        (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1) →
      (∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
        ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true) →
      (∀ (p : ℤ) (a : ℕ), 3*2^(j) ≤ a → a < 5*2^(j) → x p a = true →
        (∀ i < 2^(j+1), x p i = true ∧ x p (i + 3*2^(j+1)) = true) ∨
        (∀ b < 2^(j+3), x p b = (decide (b < 2^(j)) ||
          (decide (3*2^(j) ≤ b) && decide (b < 5*2^(j))) || decide (7*2^(j) ≤ b)))))
    (hbase : ∀ (x : ℤ → ℕ → Bool),
      (∀ p, cycle_power_dyadic_class_weight (3) (x p) =
        (Finset.range (2^(3))).sum (fun a => (x p a).toNat)) →
      (∀ i < 3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
        (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(3)-2^i)).toNat) = 1) →
      (∀ d : ℕ, 1 ≤ d → d < 2^(3) → ∀ v : ℤ,
        ∃ a : ℕ, a < 2^(3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true) →
      (∀ (p : ℤ) (a : ℕ), 3*2^(0) ≤ a → a < 5*2^(0) → x p a = true →
        (∀ i < 2^(0+1), x p i = true ∧ x p (i + 3*2^(0+1)) = true) ∨
        (∀ b < 2^(0+3), x p b = (decide (b < 2^(0)) ||
          (decide (3*2^(0) ≤ b) && decide (b < 5*2^(0))) || decide (7*2^(0) ≤ b)))) →
      (∀ (p : ℤ) (a : ℕ), 2^(0+1) ≤ a → a < 3*2^(0+1) → x p a = true →
        (∀ i < 2^(0+1), x p i = true ∧ x p (i + 3*2^(0+1)) = true) ∨
        (∀ b < 2^(0+3), x p b = (decide (b < 2^(0)) ||
          (decide (3*2^(0) ≤ b) && decide (b < 5*2^(0))) || decide (7*2^(0) ≤ b)))))
    (hstep : ∀ (j : ℕ) (x : ℤ → ℕ → Bool),
      (∀ p, cycle_power_dyadic_class_weight (j+4) (x p) =
        (Finset.range (2^(j+4))).sum (fun a => (x p a).toNat)) →
      (∀ i < j+4, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
        (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+4)-2^i)).toNat) = 1) →
      (∀ d : ℕ, 1 ≤ d → d < 2^(j+4) → ∀ v : ℤ,
        ∃ a : ℕ, a < 2^(j+4)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true) →
      (∀ (p : ℤ) (a : ℕ), 3*2^(j+1) ≤ a → a < 5*2^(j+1) → x p a = true →
        (∀ i < 2^(j+1+1), x p i = true ∧ x p (i + 3*2^(j+1+1)) = true) ∨
        (∀ b < 2^(j+1+3), x p b = (decide (b < 2^(j+1)) ||
          (decide (3*2^(j+1) ≤ b) && decide (b < 5*2^(j+1))) || decide (7*2^(j+1) ≤ b)))) →
      (∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) → (x p a || x p (a + 2^(j+3))) = true →
        (∀ i < 2^(j+1), (x p i || x p (i + 2^(j+3))) = true ∧ (x p (i + 3*2^(j+1)) || x p ((i + 3*2^(j+1)) + 2^(j+3))) = true) ∨
        (∀ b < 2^(j+3), (x p b || x p (b + 2^(j+3))) = (decide (b < 2^(j)) ||
          (decide (3*2^(j) ≤ b) && decide (b < 5*2^(j))) || decide (7*2^(j) ≤ b)))) →
      (∀ (p : ℤ) (a : ℕ), 2^(j+1+1) ≤ a → a < 3*2^(j+1+1) → x p a = true →
        (∀ i < 2^(j+1+1), x p i = true ∧ x p (i + 3*2^(j+1+1)) = true) ∨
        (∀ b < 2^(j+1+3), x p b = (decide (b < 2^(j+1)) ||
          (decide (3*2^(j+1) ≤ b) && decide (b < 5*2^(j+1))) || decide (7*2^(j+1) ≤ b)))))
    (k m n : ℕ) (hm : 1 ≤ m) (hkm : k + 1 = 2 ^ m)
    (hn : max (2 * k + 2) (k ^ 2 * (k + 2)) ≤ n) (hev : Even n) (hnd : ¬ (k + 1) ∣ n) :
    simple_graph_equivalence_covering_number (simple_graph_cycle_power n k) = m + 2 := by
  exact simple_graph_equivalence_covering_number_cycle_power_two_pow_even_not_dvd_of_outer_full
    (fun j _ x h1 h2 h3 =>
      cycle_power_dyadic_middle_offset_outer_full_or_island_of_inner_fold_induction hinner hbase hstep j x h1 h2 h3)
    k m n hm hkm hn hev hnd
