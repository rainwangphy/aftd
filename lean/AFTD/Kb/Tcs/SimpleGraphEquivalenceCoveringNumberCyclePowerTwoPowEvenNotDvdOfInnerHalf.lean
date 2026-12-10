import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphEquivalenceCoveringNumberCyclePowerTwoPowEvenNotDvdOfInnerFoldLadder
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterFullOrIslandOfInnerExponentThree
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterFullOrIslandOfInnerAndFold
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.SimpleGraphEquivalenceCoveringNumber
import AFTD.Kb.Tcs.SimpleGraphCyclePower

/-!
# simple_graph_equivalence_covering_number_cycle_power_two_pow_even_not_dvd_of_inner_half

Topic: combinatorics   Node: 31bdf3e0f9b8

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there). Conditional reduction of that statement to one statement about class models (RT-1, 2026-12-10); no claim about the open problem itself.

Conditional reduction of OP-205 to the inner half of the outer-fullness leaf. Assume (hinner) that for every j, in every tight, exactly dyadically covered, fully covered integer Boolean class model x at exponent j+3 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for every i < j+3 and vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+2^(j+3)-2^i); covered: for every 1 ≤ d < 2^(j+3) and v some a < 2^(j+3)-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis), every class with an offset in [3·2^j, 5·2^j) contains [0, 2^(j+1)) and [3·2^(j+1), 2^(j+3)) completely or equals the island [0, 2^j) ∪ [3·2^j, 5·2^j) ∪ [7·2^j, 2^(j+3)). Then for k + 1 = 2^m with m ≥ 1 and every even n ≥ max(2k + 2, k²(k + 2)) not divisible by k + 1, the equivalence covering number of the k-th power of the n-cycle is m + 2.
-/

theorem simple_graph_equivalence_covering_number_cycle_power_two_pow_even_not_dvd_of_inner_half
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
    (k m n : ℕ) (hm : 1 ≤ m) (hkm : k + 1 = 2 ^ m)
    (hn : max (2 * k + 2) (k ^ 2 * (k + 2)) ≤ n) (hev : Even n) (hnd : ¬ (k + 1) ∣ n) :
    simple_graph_equivalence_covering_number (simple_graph_cycle_power n k) = m + 2 := by
  refine simple_graph_equivalence_covering_number_cycle_power_two_pow_even_not_dvd_of_inner_fold_ladder
    hinner ?_ ?_ k m n hm hkm hn hev hnd
  · intro x ht he hc hin
    exact cycle_power_dyadic_middle_offset_outer_full_or_island_of_inner_exponent_three x ht he hc hin
  · intro j x ht he hc hin hf
    exact cycle_power_dyadic_middle_offset_outer_full_or_island_of_inner_and_fold j x ht he hc hin hf
