import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleIslandBlockNeighbourhoodSevenOfOuterFull

/-!
# cycle_power_dyadic_middle_island_block_neighbourhood_of_outer_full

Topic: combinatorics   Node: 04625862c226

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Conjectured here (RT-1, 2026-12-02): the coarse island leaf with the hypotheses the reduction can afford.

Conjecture (coarse island leaf with the vertex count and the outer-fullness property as hypotheses). Let j ≥ 3, D = 2^(j+3), g = 2^j. In a tight, exactly dyadically covered, fully covered integer Boolean class model x at exponent j+3 (x r a says that the class rooted at r contains offset a) with exactly j+4 classes through every vertex, suppose every class that contains an offset in the middle half [D/4, 3D/4) contains both outer quarters [0, D/4) and [3D/4, D) completely or is exactly the island [0, g) ∪ [3g, 5g) ∪ [7g, D), and suppose the class rooted at p is that island. Then every root r with |r - p| ≤ 7g and g dividing r - p carries a union of whole g-blocks: x r a = x r (g·⌊a/g⌋) for every a < D.
-/

theorem cycle_power_dyadic_middle_island_block_neighbourhood_of_outer_full (j : ℕ) (hj : 3 ≤ j) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (hcount : ∀ v : ℤ, (Finset.range (2^(j+3))).sum (fun a =>
      (x (v-(a : ℤ)) a).toNat) = (j+3)+1)
    (hF : ∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) → x p a = true →
      (∀ i < 2^(j+1), x p i = true ∧ x p (i + 3*2^(j+1)) = true) ∨
      (∀ b < 2^(j+3), x p b = (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))))
    (p : ℤ) (hI : ∀ b < 2^(j+3), x p b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) :
    (∀ r : ℤ, p - 7*2^j ≤ r → r ≤ p + 7*2^j → (r - p) % 2^j = 0 →
        ∀ a < 2^(j+3), x r a = x r (2^j * (a / 2^j))) := by
  exact cycle_power_dyadic_middle_island_block_neighbourhood_seven_of_outer_full j (by omega) x htight hexact hcover hF p hI
