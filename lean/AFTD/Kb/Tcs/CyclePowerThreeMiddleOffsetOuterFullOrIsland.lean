import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterFullOrIslandOfInnerExponentThree
import AFTD.Kb.Tcs.CyclePowerThreeInnerOffsetOuterFullOrIsland

/-!
# cycle_power_three_middle_offset_outer_full_or_island

Topic: combinatorics   Node: 91b0cba6b8d3

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-11); no claim about the open problem itself.

Let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent 3, D = 8 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for i < 3 and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+8-2^i); covered: for 1 <= d < 8 and every v some a < 8-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Then every class that contains one of the offsets 2, 3, 4, 5 contains the offsets 0, 1, 6, 7 or is exactly the island {0, 3, 4, 7}. This is the case j = 0 (exponent 3) of the conjecture cycle_power_dyadic_middle_offset_outer_full_or_island, with no hypothesis left.
-/

theorem cycle_power_three_middle_offset_outer_full_or_island (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight 3 (x p) =
      (Finset.range (2^3)).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < 3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^3-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^3 → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^3-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true) :
    ∀ (p : ℤ) (a : ℕ), 2 ≤ a → a < 6 → x p a = true →
      (∀ i < 2, x p i = true ∧ x p (i + 6) = true) ∨
      (∀ b < 8, x p b = (decide (b < 1) || (decide (3 ≤ b) && decide (b < 5)) || decide (7 ≤ b))) := by
  exact cycle_power_dyadic_middle_offset_outer_full_or_island_of_inner_exponent_three x htight hexact hcover
    (cycle_power_three_inner_offset_outer_full_or_island x htight hexact hcover)
