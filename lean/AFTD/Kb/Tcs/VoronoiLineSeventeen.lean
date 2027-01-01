import AFTD.Prelude
import AFTD.Kb.Tcs.VoronoiLineReplyScore
import AFTD.Kb.Tcs.VoronoiLinePowersReply

/-!
# voronoi_line_seventeen

Topic: combinatorics   Node: 16ee5fa3921f

Provenance: formalization of a published result. Source: Exact worst-case scores in the one-round discrete Voronoi game on a line, v1.0 (https://joshuawicoff.com/voronoi-game-line/Voronoi-Line-v1.0.pdf), submitted by @jowicoff in rainwangphy/aftd-platform issue #9, Section 1.

For every finite set P of real numbers with P.card = 4 there exists a finite set Q of real numbers with Q.card = 3 such that voronoi_line_reply_score V P Q is at least 9, where V is the multiset obtained by mapping i to the real number 2^i on the natural indices 0 through 16, once each.
-/

theorem voronoi_line_seventeen (P : Finset ℝ) (hp : P.card = 4) :
    ∃ Q : Finset ℝ, Q.card = 3 ∧ 9 ≤
      voronoi_line_reply_score ((Finset.range 17).val.map (fun i => (2:ℝ)^i)) P Q := by
  exact voronoi_line_powers_reply 17 4 3 2 3 (by decide) (by decide) P hp
