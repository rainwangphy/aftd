import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583LadderOffCenter
import AFTD.Kb.Tcs.Op3583AngularLadder

/-!
# constant_distance_potential_of_angular_ladder

Topic: combinatorics   Node: 736f5242d934

Provenance: original. Related work: OP-3583, arXiv:2612.17520, Conjecture 4.3 and equations (2), (5) and (6). This conditional result connects the radial comparison to the complete geometry for arbitrary degree and dimension. An angular ladder consists solely of univariate polynomial tests.

Let d, p, D and N be natural numbers with d ≥ 2, p ≥ 2 and D > 0. Suppose op3583_angular_ladder d p D holds. For N indexed points a_i in real Euclidean d-space, a center c and R > 0, suppose at least one a_i is different from c and the sum over i of the (2p)th powers of the distances from x to a_i is constant over all x with distance R from c. Then at least D indices satisfy a_i ≠ c. If N equals D, the family a is injective and there exists a positive b with all distances from a_i to c equal to b. For this b and each integer j from 1 to p and unit vector u, the sum of the jth powers of the inner products of u with b⁻¹ times (a_i−c) equals zero for odd j and N times the product of (2l+1)/(d+2l) over l from zero through j/2−1 for even j.
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem constant_distance_potential_of_angular_ladder (d p D N : ℕ)
    (hd : 2 ≤ d) (hp : 2 ≤ p) (hD : 0 < D) (h : op3583_angular_ladder d p D)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d))
    (R : ℝ) (hR : 0 < R) (ha : ∃ i, a i ≠ c)
    (hconst : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x - c‖ = R →
      (∑ i, ‖x - a i‖ ^ (2*p)) = K) :
    D ≤ {i : Fin N | a i ≠ c}.ncard ∧
    (N = D → Function.Injective a ∧
      ∃ b : ℝ, 0 < b ∧ (∀ i, ‖a i - c‖ = b) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ p → ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
          (∑ i, (inner ℝ u ((b⁻¹) • (a i - c))) ^ j) =
            if Even j then (N : ℝ) * ∏ l ∈ Finset.range (j/2),
              ((2*(l : ℝ)+1) / ((d:ℝ)+2*(l : ℝ))) else 0) := by
  classical
  let P := fun i => a i ≠ c
  obtain ⟨i₀,hi₀⟩ := ha
  let : Nonempty (Subtype P) := ⟨⟨i₀,hi₀⟩⟩
  have hc : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x-c‖ = R →
      (∑ i : Subtype P, ‖x - a i‖^(2*p)) = K := by
    obtain ⟨K,hK⟩ := hconst
    refine ⟨K-∑ _i : {i // ¬ P i}, R^(2*p),fun x hx => ?_⟩
    rw [eq_sub_iff_add_eq,← hK x hx,← Fintype.sum_subtype_add_sum_subtype P]
    congr 1
    apply sum_congr rfl
    intro i _
    have hi : a i = c := by simpa [P] using i.property
    rw [hi,hx]
  have hb := (op3583_ladder_off_center hd hp hD h (fun i : Subtype P => a i) c R hR
    (fun i => i.property) hc).1
  have hn : D ≤ {i : Fin N | a i ≠ c}.ncard := by
    rw [← Set.fintypeCard_eq_ncard]
    exact hb
  refine ⟨hn,fun hN => ?_⟩
  let : Nonempty (Fin N) := ⟨i₀⟩
  have he : ∀ i, a i ≠ c := by
    rw [Set.ncard_eq_toFinset_card'] at hn
    have hs := eq_univ_of_card {i : Fin N | a i ≠ c}.toFinset
      (le_antisymm (card_le_univ _) (by rw [Fintype.card_fin]; omega))
    intro i
    have hi : i ∈ {i : Fin N | a i ≠ c}.toFinset := by rw [hs]; exact mem_univ _
    simpa using hi
  simpa only [Fintype.card_fin] using
    (op3583_ladder_off_center hd hp hD h a c R hR he hconst).2 (by rw [Fintype.card_fin,hN])
