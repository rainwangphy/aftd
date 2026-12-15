import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583Ladder6
import AFTD.Kb.Tcs.ConstantDistancePotentialOfAngularLadder
import AFTD.Kb.Tcs.SphericalDesignFisherNumber
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# constant_distance_potential_twelfth_power_rigidity

Topic: combinatorics   Node: bab485f20a05

Provenance: original. Related work: OP-3583, arXiv:2612.17520, Conjecture 4.3 with p = 6. Use the paired contribution of equations (5) and (6) and verify the angular tests uniformly in the dimension.

Let d and N be natural numbers with d at least two. For N indexed points a_i in real Euclidean d-space, a center c and R > 0, suppose at least one a_i is different from c and the sum over i of the twelfth powers of the distances from x to a_i is constant over all x with distance R from c. Then at least spherical_design_fisher_number d 6 indices satisfy a_i ≠ c. If N equals spherical_design_fisher_number d 6, the family a is injective and there exists a positive b with all distances from a_i to c equal to b. For this b and each integer j from 1 to 6 and unit vector u, the sum of the jth powers of the inner products of u with b⁻¹ times (a_i−c) equals zero for odd j and N times the product of (2l+1)/(d+2l) over l from zero through j/2−1 for even j.
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem constant_distance_potential_twelfth_power_rigidity (d N : ℕ) (hd : 2 ≤ d)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d))
    (R : ℝ) (hR : 0 < R) (ha : ∃ i, a i ≠ c)
    (hconst : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x - c‖ = R →
      (∑ i, ‖x - a i‖ ^ 12) = K) :
    (spherical_design_fisher_number d 6) ≤ {i : Fin N | a i ≠ c}.ncard ∧
    (N = (spherical_design_fisher_number d 6) → Function.Injective a ∧
      ∃ b : ℝ, 0 < b ∧ (∀ i, ‖a i - c‖ = b) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ 6 → ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
          (∑ i, (inner ℝ u ((b⁻¹) • (a i - c))) ^ j) =
            if Even j then (N : ℝ) * ∏ l ∈ Finset.range (j/2),
              ((2*(l : ℝ)+1) / ((d:ℝ)+2*(l : ℝ))) else 0) := by
  have h3 := Nat.descFactorial_eq_factorial_mul_choose (d+2) 3
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (d+1) 2
  norm_num [Nat.descFactorial,Nat.factorial] at h3 h2
  have hp : 0 < (d+2).choose 3 := Nat.choose_pos (by omega)
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hc : spherical_design_fisher_number d 6 = (d+2).choose 3 + (d+1).choose 2 := by
    norm_num [spherical_design_fisher_number,show Even 6 from ⟨3,rfl⟩]
    rw [show d+3-2 = d+1 by omega]
  have hf : (spherical_design_fisher_number d 6:ℝ) = (d:ℝ)*(d+1)*(d+5)/6 := by
    rw [hc,Nat.cast_add]
    have eq : 6*((d+2).choose 3+(d+1).choose 2) = d*(d+1)*(d+5) := by
      nlinarith [h3,h2]
    rw [eq_div_iff (by norm_num : (6:ℝ) ≠ 0),mul_comm]
    exact_mod_cast eq
  exact constant_distance_potential_of_angular_ladder d 6 _ N hd (by decide) (by omega)
    (op3583_ladder6 d hd' _ hf) a c R hR ha hconst
