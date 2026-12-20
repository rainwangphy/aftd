import AFTD.Prelude
import AFTD.Kb.Tcs.PlanarConsecutiveDistancePowersCardGePPlusTwo

/-!
# planar_consecutive_distance_powers_card_gt_p_plus_one

Topic: combinatorics   Node: 3b8d17461e29

Provenance: original. Related work: arXiv:2612.17520 (Constant distance potentials, cross-polytopes and tight spherical 5-designs)

For every natural number p ≥ 4 and every finite set A of points in Euclidean 2-space such that every a ∈ A satisfies a ≠ 0, there exist a₁, a₂ ∈ A with ‖a₁‖ ≠ ‖a₂‖, and there exist real constants C₁ and C₂ such that ∑_{a ∈ A} ‖u - a‖^(2p) = C₁ and ∑_{a ∈ A} ‖u - a‖^(2p - 2) = C₂ for all unit vectors ‖u‖ = 1, the cardinality of A is strictly greater than p + 1 (p + 1 < |A|).
-/

/-- Every finite planar multi-shell set with two constant consecutive distance potentials has cardinality strictly greater than p + 1. -/
theorem planar_consecutive_distance_powers_card_gt_p_plus_one
    (p : ℕ) (hp : 4 ≤ p) (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hA0 : ∀ a ∈ A, a ≠ 0)
    (hdiff : ∃ a₁ ∈ A, ∃ a₂ ∈ A, ‖a₁‖ ≠ ‖a₂‖)
    (hC₁ : ∃ C₁ : ℝ, ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 →
      (∑ a ∈ A, ‖u - a‖ ^ (2 * p)) = C₁)
    (hC₂ : ∃ C₂ : ℝ, ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 →
      (∑ a ∈ A, ‖u - a‖ ^ (2 * p - 2)) = C₂) :
    p + 1 < A.card := by first | exact planar_consecutive_distance_powers_card_ge_p_plus_two | (apply planar_consecutive_distance_powers_card_ge_p_plus_two <;> assumption) | (apply planar_consecutive_distance_powers_card_ge_p_plus_two <;> simp_all) | simpa using planar_consecutive_distance_powers_card_ge_p_plus_two
