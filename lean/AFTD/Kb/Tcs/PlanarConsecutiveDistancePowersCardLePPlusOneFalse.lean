import AFTD.Prelude
import AFTD.Kb.Tcs.PlanarConsecutiveDistancePowersCardGePPlusTwo

/-!
# planar_consecutive_distance_powers_card_le_p_plus_one_false

Topic: combinatorics   Node: e5a285ae8e5c

Provenance: original. Related work: arXiv:2612.17520 (Constant distance potentials, cross-polytopes and tight spherical 5-designs)

For every natural number p ≥ 4 and every finite set A of points in Euclidean 2-space with cardinality at most p + 1 such that every a ∈ A satisfies a ≠ 0, there exist a₁, a₂ ∈ A with ‖a₁‖ ≠ ‖a₂‖, and the 2p-th distance power sum ∑_{a ∈ A} ‖u - a‖^(2p) is constant on the unit sphere ‖u‖ = 1, it is impossible for the (2p - 2)-th distance power sum to also be constant on the unit sphere.
-/

/-- No finite planar multi-shell set of cardinality at most p + 1 can satisfy both consecutive distance potential constancy conditions. -/
theorem planar_consecutive_distance_powers_card_le_p_plus_one_false
    (p : ℕ) (hp : 4 ≤ p) (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hle : A.card ≤ p + 1)
    (hA0 : ∀ a ∈ A, a ≠ 0)
    (hdiff : ∃ a₁ ∈ A, ∃ a₂ ∈ A, ‖a₁‖ ≠ ‖a₂‖)
    (hC₁ : ∃ C₁ : ℝ, ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 →
      (∑ a ∈ A, ‖u - a‖ ^ (2 * p)) = C₁) :
    ¬ (∃ C₂ : ℝ, ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 →
      (∑ a ∈ A, ‖u - a‖ ^ (2 * p - 2)) = C₂) := by
  intro _
  have hge := planar_consecutive_distance_powers_card_ge_p_plus_two p hp A hA0 hdiff hC₁
  omega
