import AFTD.Prelude
import AFTD.Kb.Tcs.VoronoiLineSuffices
import AFTD.Kb.Tcs.VoronoiLineReplyScoreMono
import AFTD.Kb.Tcs.VoronoiLineReplyScore

/-!
# voronoi_line_suffices_mono

Topic: combinatorics   Node: e08cdeb9d3e4

Provenance: helper lemma. arXiv:2609.24936v1, Lemma 5 and Definition 1. Used for the lower bound on the least budget.

If k sites suffice against l replies and k ≤ k′ then k′ sites suffice against l replies.
-/

theorem voronoi_line_suffices_mono {k k' l : ℕ} (h : voronoi_line_suffices k l)
    (hk : k ≤ k') : voronoi_line_suffices k' l := by
  refine ⟨lt_of_lt_of_le h.1 hk, fun V => ?_⟩
  obtain ⟨P,hP,hw⟩ := h.2 V
  obtain ⟨P',hp,hP'⟩ := Infinite.exists_superset_card_eq P k' (hP.le.trans hk)
  refine ⟨P',hP',fun Q hQ => ?_⟩
  exact le_trans (Nat.mul_le_mul_left 2 (voronoi_line_reply_score_mono V hp
    (Finset.Subset.refl Q))) (hw Q hQ)
