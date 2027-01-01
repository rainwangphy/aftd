import AFTD.Prelude
import AFTD.Kb.Tcs.VoronoiLineReplyScore

/-!
# voronoi_line_reply_score_mono

Topic: combinatorics   Node: b4c1e48b1bde

Provenance: helper lemma. Exact worst-case scores in the one-round discrete Voronoi game on a line, v1.0 (https://joshuawicoff.com/voronoi-game-line/Voronoi-Line-v1.0.pdf), submitted by @jowicoff in rainwangphy/aftd-platform issue #9, Section 2, padding placements.

For a multiset of voters, enlarging the first set of sites and shrinking the reply can only decrease the score of the reply.
-/

theorem voronoi_line_reply_score_mono (V : Multiset ℝ) {P P' Q Q' : Finset ℝ}
    (hp : P ⊆ P') (hq : Q ⊆ Q') :
    voronoi_line_reply_score V P' Q ≤ voronoi_line_reply_score V P Q' := by
  apply Multiset.card_le_card
  refine Multiset.le_filter.mpr ⟨Multiset.filter_le _ _, ?_⟩
  intro x hx
  obtain ⟨q, hq', h⟩ := (Multiset.mem_filter.mp hx).2
  exact ⟨q, hq hq', fun p h' => h p (hp h')⟩
