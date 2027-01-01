import AFTD.Prelude
import AFTD.Kb.Tcs.VoronoiLineSuffices
import AFTD.Kb.Tcs.VoronoiLineFourInsufficient

/-!
# voronoi_line_conjecture_one_false

Topic: combinatorics   Node: 79692184d8be

Provenance: formalization of a published result. Source: Exact worst-case scores in the one-round discrete Voronoi game on a line, v1.0 (https://joshuawicoff.com/voronoi-game-line/Voronoi-Line-v1.0.pdf), submitted by @jowicoff in rainwangphy/aftd-platform issue #9, Section 1 and Theorem 2, refuting arXiv:2609.24936v1, Conjecture 1 using Definition 1.

The following assertion is false. For every natural number l ≥ 2, l+1 is the least element of the set of natural numbers k satisfying voronoi_line_suffices k l.
-/

theorem voronoi_line_conjecture_one_false :
    ¬ ∀ l : ℕ, 2 ≤ l → IsLeast {k : ℕ | voronoi_line_suffices k l} (l+1) := by
  intro h
  exact voronoi_line_four_insufficient (h 3 (by decide)).1
