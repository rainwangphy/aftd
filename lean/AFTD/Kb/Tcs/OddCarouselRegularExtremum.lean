import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.Tcs.DigraphInducedCopyCount
import AFTD.Kb.Tcs.CarouselTournament
import AFTD.Kb.Tcs.RegularSubtournamentSets
import AFTD.Kb.Tcs.Op3412BinomialSupportCount
import AFTD.Kb.Tcs.Op3412ExactMaximum
import AFTD.Kb.Tcs.CarouselInducedCopyCountLeRegular
import AFTD.Kb.Tcs.RegularOddSubtournamentSetsCardLe
import AFTD.Kb.Tcs.ExistsTournamentCarouselCopyCountEq
import AFTD.Kb.Tcs.OddCarouselBinomialRatioTendsto

/-!
# odd_carousel_regular_extremum

Topic: combinatorics   Node: 8dc845e2777b

Provenance: original. Related work: Finite strengthening of Coregliano, arXiv:1503.04124, Conjecture 5.4 (OP-3410). Related work includes Sikora and Kuc, arXiv:2612.14000v3, Theorems 1.1 and 7.7, and Burke et al., arXiv:2103.07047, Conjecture 3. The simultaneous sharp bound over all regular types is proposed here.

For each natural k ≥ 1 set m = 2k+1 and B(n) = binom(⌊(n+m)/2⌋,m) + binom(⌊(n+m−1)/2⌋,m). For every natural n and every tournament T on Fin n, the number of vertex sets inducing the carousel R_m is at most the number of regular m-vertex sets of T, which in turn is at most B(n). For each n some tournament on Fin n has exactly B(n) vertex sets inducing R_m. Moreover the real ratio B(n)/binom(n,m) tends to 1/4^k as n tends to infinity.
-/

theorem odd_carousel_regular_extremum (k : ℕ) (hk : 1 ≤ k) :
    let m := 2 * k + 1
    let B := fun n : ℕ => ((n + m) / 2).choose m + ((n + m - 1) / 2).choose m
    (∀ n : ℕ,
      (∀ T : Digraph (Fin n), digraph_is_tournament T →
        digraph_induced_copy_count (carousel_tournament k) T ≤
          ((regular_subtournament_sets T).filter (fun X => X.card = m)).card ∧
        ((regular_subtournament_sets T).filter (fun X => X.card = m)).card ≤ B n) ∧
      (∃ T : Digraph (Fin n), digraph_is_tournament T ∧
        digraph_induced_copy_count (carousel_tournament k) T = B n)) ∧
    Filter.Tendsto (fun n : ℕ => (B n : ℝ) / (n.choose m : ℝ))
      Filter.atTop (nhds (((4 : ℝ) ^ k)⁻¹)) := by
  intro m B
  refine ⟨?_, odd_carousel_binomial_ratio_tendsto k hk⟩
  intro n
  exact ⟨fun T ht => ⟨carousel_induced_copy_count_le_regular k hk n T ht,
    regular_odd_subtournament_sets_card_le k hk n T ht⟩,
    exists_tournament_carousel_copy_count_eq k hk n⟩
