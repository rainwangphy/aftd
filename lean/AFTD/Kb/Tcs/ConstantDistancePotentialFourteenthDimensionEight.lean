import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583FourteenthOffCenter

/-!
# constant_distance_potential_fourteenth_dimension_eight

Topic: combinatorics   Node: 373fd40a97fd

Provenance: original. Related work: OP-3583, arXiv:2612.17520, Conjecture 4.3 with d = 8 and p = 7. Section 4.4 leaves the sign of the paired contribution open. We prove strict positivity for unequal radii and extract the moment equations by finite rotations. The conclusion is the 7-design characterization. No classification up to orthogonal equivalence is assumed or asserted.

Let N be a natural number and let a be an indexed family of N points in real Euclidean eight-space, with repetitions allowed. Let c be a point and R a positive real number. Assume some a_i differs from c and the sum over i of the fourteenth powers of the distances from x to a_i is constant for all x at distance R from c. At least 240 indices have a_i different from c. If N is 240, a is injective and there exists b > 0 with every a_i at distance b from c such that for each natural j from 1 through 7 and each unit vector u the sum over i of the j-th powers of the inner products of u with (a_i − c)/b equals zero for odd j and N times the product of (2l+1)/(8+2l) for l from 0 through j/2−1 for even j.
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem constant_distance_potential_fourteenth_dimension_eight (N : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin 8)) (c : EuclideanSpace ℝ (Fin 8))
    (R : ℝ) (hR : 0 < R) (ha : ∃ i, a i ≠ c)
    (hconst : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin 8), ‖x - c‖ = R →
      (∑ i, ‖x - a i‖ ^ 14) = K) :
    240 ≤ {i : Fin N | a i ≠ c}.ncard ∧
    (N = 240 → Function.Injective a ∧
      ∃ b : ℝ, 0 < b ∧ (∀ i, ‖a i - c‖ = b) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ 7 → ∀ u : EuclideanSpace ℝ (Fin 8), ‖u‖ = 1 →
          (∑ i, (inner ℝ u ((b⁻¹) • (a i - c))) ^ j) =
            if Even j then (N : ℝ) * ∏ l ∈ Finset.range (j/2),
              ((2*(l : ℝ)+1) / (8+2*(l : ℝ))) else 0) := by
  classical
  let P := fun i => a i ≠ c
  obtain ⟨i₀,hi₀⟩ := ha
  letI : Nonempty (Subtype P) := ⟨⟨i₀,hi₀⟩⟩
  have hc : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin 8), ‖x-c‖ = R →
      (∑ i : Subtype P, ‖x - a i‖^14) = K := by
    obtain ⟨K,hK⟩ := hconst
    refine ⟨K-∑ _i : {i // ¬ P i}, R^14,fun x hx => ?_⟩
    rw [eq_sub_iff_add_eq,← hK x hx,← Fintype.sum_subtype_add_sum_subtype P]
    congr 1
    apply sum_congr rfl
    intro i _
    have hi : a i = c := by simpa [P] using i.property
    rw [hi,hx]
  have hb := (op3583_fourteenth_off_center (fun i : Subtype P => a i) c R hR
    (fun i => i.property) hc).1
  have hn : 240 ≤ {i : Fin N | a i ≠ c}.ncard := by
    rw [← Set.fintypeCard_eq_ncard]
    exact hb
  refine ⟨hn,fun hN => ?_⟩
  letI : Nonempty (Fin N) := ⟨i₀⟩
  have he : ∀ i, a i ≠ c := by
    rw [Set.ncard_eq_toFinset_card'] at hn
    have hs := eq_univ_of_card {i : Fin N | a i ≠ c}.toFinset
      (le_antisymm (card_le_univ _) (by rw [Fintype.card_fin]; omega))
    intro i
    have hi : i ∈ {i : Fin N | a i ≠ c}.toFinset := by rw [hs]; exact mem_univ _
    simpa using hi
  simpa only [Fintype.card_fin] using
    (op3583_fourteenth_off_center a c R hR he hconst).2 (by rw [Fintype.card_fin,hN])
