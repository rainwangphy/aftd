import AFTD.Prelude
import AFTD.Kb.Tcs.VoronoiLineSuffices
import AFTD.Kb.Tcs.VoronoiLineSufficesMono
import AFTD.Kb.Tcs.VoronoiLinePowersReply
import AFTD.Kb.Tcs.VoronoiLineUpper
import AFTD.Kb.Tcs.VoronoiLineReplyScore

/-!
# voronoi_line_threshold

Topic: combinatorics   Node: 9985076779b0

Provenance: formalization of a published result. Source: Exact worst-case scores in the one-round discrete Voronoi game on a line, v1.0 (https://joshuawicoff.com/voronoi-game-line/Voronoi-Line-v1.0.pdf), submitted by @jowicoff in rainwangphy/aftd-platform issue #9, Theorem 2, first assertion. Upper bound from arXiv:2609.24936v1, Theorem 3.

For every natural number l ≥ 1 the least element of the set of natural numbers k for which voronoi_line_suffices k l holds is 2l−1.
-/

theorem voronoi_line_threshold (l : ℕ) (hl : 1 ≤ l) :
    IsLeast {k : ℕ | voronoi_line_suffices k l} (2*l-1) := by
  refine ⟨voronoi_line_upper l hl, ?_⟩
  intro k hk
  change voronoi_line_suffices k l at hk
  by_contra! hlt
  have hw := voronoi_line_suffices_mono hk (show k ≤ 2*l-2 by omega)
  let n := (2*l-2+1)*(l-1) + l + (2*l-2)
  obtain ⟨P,hp,hw'⟩ := hw.2 ((Finset.range n).val.map (fun i => (2:ℝ)^i))
  obtain ⟨Q,hq,hwin⟩ :=
    voronoi_line_powers_reply n (2*l-2) l (l-1) l (by omega) le_rfl P hp
  specialize hw' Q hq
  rw [Multiset.card_map, ← Finset.card_def, Finset.card_range] at hw'
  rw [min_self] at hwin
  have hb : 2*(l*(l-1) + l) = n + 1 := by
    have ht : 2*l-2+1 = 2*(l-1)+1 := by omega
    unfold n
    rw [ht]
    have hg : 2*l-2 = 2*(l-1) := by omega
    rw [hg]
    generalize hu : l-1 = u
    have he : l = u + 1 := by omega
    rw [he]
    ring
  omega
