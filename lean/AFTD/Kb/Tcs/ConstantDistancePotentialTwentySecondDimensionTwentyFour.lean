import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583Dim24Ladder
import AFTD.Kb.Tcs.ConstantDistancePotentialOfAngularLadder
import AFTD.Kb.Tcs.Op3583AngularLadder

/-!
# constant_distance_potential_twenty_second_dimension_twenty_four

Topic: combinatorics   Node: edcb53b007ca

Provenance: original. Related work: OP-3583, arXiv:2612.17520, Conjecture 4.3 at d = 24 and p = 11. The Fisher number there is twice binomial(28,5) = 196560. The conclusion gives the design moments without any classification up to isometry.

Let N be a natural number and d = 24. For N indexed points a_i in real Euclidean d-space, a center c and R > 0, suppose at least one a_i is different from c and the sum over i of the twenty-second powers of the distances from x to a_i is constant over all x with distance R from c. Then at least 196560 indices satisfy a_i ≠ c. If N equals 196560, the family a is injective and there exists a positive b with all distances from a_i to c equal to b. For this b and each integer j from 1 to 11 and unit vector u, the sum of the jth powers of the inner products of u with b⁻¹ times (a_i−c) equals zero for odd j and N times the product of (2l+1)/(d+2l) over l from zero through j/2−1 for even j.
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem constant_distance_potential_twenty_second_dimension_twenty_four (N : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin 24)) (c : EuclideanSpace ℝ (Fin 24))
    (R : ℝ) (hR : 0 < R) (ha : ∃ i, a i ≠ c)
    (hconst : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin 24), ‖x - c‖ = R →
      (∑ i, ‖x - a i‖ ^ 22) = K) :
    196560 ≤ {i : Fin N | a i ≠ c}.ncard ∧
    (N = 196560 → Function.Injective a ∧
      ∃ b : ℝ, 0 < b ∧ (∀ i, ‖a i - c‖ = b) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ 11 → ∀ u : EuclideanSpace ℝ (Fin 24), ‖u‖ = 1 →
          (∑ i, (inner ℝ u ((b⁻¹) • (a i - c))) ^ j) =
            if Even j then (N : ℝ) * ∏ l ∈ Finset.range (j/2),
              ((2*(l : ℝ)+1) / ((24:ℝ)+2*(l : ℝ))) else 0) := by
  exact constant_distance_potential_of_angular_ladder 24 11 196560 N (by decide) (by decide)
    (by decide) (by simpa using op3583_dim24_ladder) a c R hR ha hconst
