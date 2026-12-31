import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.Tcs.DigraphInducedCopyCount
import AFTD.Kb.Tcs.CarouselTournament
import AFTD.Kb.Tcs.CanonicalCarouselTournament
import AFTD.Kb.Tcs.OddCarouselRegularExtremum
import AFTD.Kb.Tcs.CarouselSupportEquality
import AFTD.Kb.Tcs.CarouselLightWalk
import AFTD.Kb.Tcs.CarouselExchangeRigidity
import AFTD.Kb.Tcs.CarouselInducedCopyCountEqCanonical
import AFTD.Kb.Tcs.CanonicalCarouselFourDensityTendsto
import AFTD.Kb.Tcs.CanonicalCarouselDensityForcing

/-!
# odd_carousel_limit_forcing

Topic: combinatorics   Node: edb8706c998e

Provenance: formalization of a published result. Source: Coregliano, Quasi-Carousel Tournaments, arXiv:1503.04124, Conjecture 5.5. Finite epsilon-delta formulation via Theorem 3.1 and Corollary 3.4 there, using OP-3410 for the maximum density.

For every natural k greater than two and every real ε > 0 there exist a real δ > 0 and a natural N such that for every natural n ≥ N and every tournament T on Fin n, if the number of vertex subsets inducing the (2k+1)-vertex carousel divided by binom(n,2k+1) is at least 1/4^k minus δ, then the number of vertex subsets inducing the canonical four-vertex carousel divided by binom(n,4) differs from 1/2 in absolute value by less than ε.
-/

theorem odd_carousel_limit_forcing (k : ℕ) (hk : 2 < k) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ T : Digraph (Fin n), digraph_is_tournament T →
        ((4 : ℝ) ^ k)⁻¹ - δ ≤
          (digraph_induced_copy_count (carousel_tournament k) T : ℝ) /
            (n.choose (2 * k + 1) : ℝ) →
        |(digraph_induced_copy_count (canonical_carousel_tournament 4) T : ℝ) /
          (n.choose 4 : ℝ) - 1 / 2| < ε := by
  intro ε he
  obtain ⟨δ,dp,N,h⟩ := canonical_carousel_density_forcing k hk (ε/2) (half_pos he)
  obtain ⟨M,hi⟩ := Filter.eventually_atTop.1
    (Metric.tendsto_nhds.mp canonical_carousel_four_density_tendsto (ε/2) (half_pos he))
  refine ⟨δ,dp,max N M,?_⟩
  intro n hn T ht low
  rw [carousel_induced_copy_count_eq_canonical] at low
  have a := h n (by omega) T ht low
  have b := hi n (by omega)
  rw [Real.dist_eq] at b
  rw [abs_lt] at a b ⊢
  constructor <;> linarith
