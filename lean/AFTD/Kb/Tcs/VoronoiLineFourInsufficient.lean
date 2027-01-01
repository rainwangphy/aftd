import AFTD.Prelude
import AFTD.Kb.Tcs.VoronoiLineSuffices
import AFTD.Kb.Tcs.VoronoiLineSeventeen
import AFTD.Kb.Tcs.VoronoiLineReplyScore

/-!
# voronoi_line_four_insufficient

Topic: combinatorics   Node: 5f1f36949feb

Provenance: helper lemma. Exact worst-case scores in the one-round discrete Voronoi game on a line, v1.0 (https://joshuawicoff.com/voronoi-game-line/Voronoi-Line-v1.0.pdf), submitted by @jowicoff in rainwangphy/aftd-platform issue #9, Section 1, applied to arXiv:2609.24936v1, Definition 1.

Four sites do not suffice against three on the real line.
-/

theorem voronoi_line_four_insufficient : ¬ voronoi_line_suffices 4 3 := by
  intro h
  obtain ⟨P,hp,hwin⟩ := h.2 ((Finset.range 17).val.map (fun i => (2:ℝ)^i))
  obtain ⟨Q,hq,h9⟩ := voronoi_line_seventeen P hp
  specialize hwin Q hq
  rw [Multiset.card_map, ← Finset.card_def, Finset.card_range] at hwin
  omega
