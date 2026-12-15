import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583PlanarLadder
import AFTD.Kb.Tcs.ConstantDistancePotentialOfAngularLadder
import AFTD.Kb.Tcs.Op3583AngularLadder

/-!
# constant_distance_potential_planar_rigidity

Topic: combinatorics   Node: e605fea99212

Provenance: original. Related work: OP-3583, arXiv:2612.17520, Conjecture 4.3 for d = 2 and every p ≥ 2. Related to arXiv:2612.15239 on distinct planar configurations up to size 606. The equality conclusion here is given by directional moments.

Let p and N be natural numbers with p ≥ 2 and put d = 2. For N indexed points a_i in real Euclidean d-space, a center c and R > 0, suppose at least one a_i is different from c and the sum over i of the (2p)th powers of the distances from x to a_i is constant over all x with distance R from c. Then at least p+1 indices satisfy a_i ≠ c. If N equals p+1, the family a is injective and there exists a positive b with all distances from a_i to c equal to b. For this b and each integer j from 1 to p and unit vector u, the sum of the jth powers of the inner products of u with b⁻¹ times (a_i−c) equals zero for odd j and N times the product of (2l+1)/(d+2l) over l from zero through j/2−1 for even j.
-/

open Finset Filter Topology
set_option maxHeartbeats 9600000
set_option maxRecDepth 4000

theorem constant_distance_potential_planar_rigidity (p N : ℕ) (hp : 2 ≤ p)
    (a : Fin N → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2))
    (R : ℝ) (hR : 0 < R) (ha : ∃ i, a i ≠ c)
    (hconst : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), ‖x - c‖ = R →
      (∑ i, ‖x - a i‖ ^ (2*p)) = K) :
    (p+1) ≤ {i : Fin N | a i ≠ c}.ncard ∧
    (N = (p+1) → Function.Injective a ∧
      ∃ b : ℝ, 0 < b ∧ (∀ i, ‖a i - c‖ = b) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ p → ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 →
          (∑ i, (inner ℝ u ((b⁻¹) • (a i - c))) ^ j) =
            if Even j then (N : ℝ) * ∏ l ∈ Finset.range (j/2),
              ((2*(l : ℝ)+1) / ((2:ℝ)+2*(l : ℝ))) else 0) := by
  exact constant_distance_potential_of_angular_ladder 2 p (p+1) N (by decide) hp (by omega)
    (by simpa using op3583_planar_ladder p) a c R hR ha hconst
