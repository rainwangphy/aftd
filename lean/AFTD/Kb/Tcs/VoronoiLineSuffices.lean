import AFTD.Prelude
import AFTD.Kb.Tcs.VoronoiLineReplyScore

/-!
# voronoi_line_suffices

Topic: combinatorics   Node: ae8418988bfc

Provenance: formalization of a published result. Source: arXiv:2609.24936v1, Definition 1. The defining predicate for the minimum is written directly with the two players’ quantifiers.

For natural numbers k and l, voronoi_line_suffices k l means that k is positive and for every multiset V of real voters there is a finite set P of exactly k real sites such that every finite set Q of exactly l real sites satisfies 2 times voronoi_line_reply_score V P Q ≤ V.card. Thus P retains at least half the votes.
-/

/-- For natural numbers k and l, voronoi_line_suffices k l means that k is positive and for every multiset V of real voters there is a finite set P of exactly k real sites such that every finite set Q of exactly l real sites satisfies 2 times voronoi_line_reply_score V P Q ≤ V.card. Thus P retains at least half the votes. -/
def voronoi_line_suffices (k l : ℕ) : Prop :=
  0 < k ∧ ∀ V : Multiset ℝ, ∃ P : Finset ℝ, P.card = k ∧
    ∀ Q : Finset ℝ, Q.card = l → 2 * voronoi_line_reply_score V P Q ≤ V.card
