import AFTD.Prelude
import AFTD.Kb.Tcs.VoronoiLineSuffices
import AFTD.Kb.Tcs.VoronoiLineReplyScoreMono
import AFTD.Kb.Tcs.VoronoiLineBalanced
import AFTD.Kb.Tcs.VoronoiLineScoreBound
import AFTD.Kb.Tcs.VoronoiLineReplyScore

/-!
# voronoi_line_upper

Topic: combinatorics   Node: 03c1e2b8b628

Provenance: formalization of a published result. Source: arXiv:2609.24936v1, Theorem 3, using a direct bound for the union of the votes won by individual reply sites.

For every natural number l ≥ 1, voronoi_line_suffices (2l−1) l holds.
-/

theorem voronoi_line_upper (l : ℕ) (hl : 1 ≤ l) :
    voronoi_line_suffices (2*l-1) l := by
  refine ⟨by omega, fun V => ?_⟩
  let B := V.card / (2*l)
  have hpos : 0 < 2*l := by omega
  have hsize : V.card < (2*l-1+1)*(B+1) := by
    rw [Nat.sub_add_cancel hpos, Nat.mul_add, Nat.mul_one]
    have hm := Nat.mod_lt V.card hpos
    have he := Nat.mod_add_div V.card (2*l)
    unfold B
    omega
  obtain ⟨P,hP,hcap⟩ := voronoi_line_balanced (2*l-1) B V hsize
  obtain ⟨P',hp,hcard⟩ := Infinite.exists_superset_card_eq P (2*l-1) hP
  refine ⟨P',hcard,fun Q hQ => ?_⟩
  have h := (voronoi_line_reply_score_mono V hp (Finset.Subset.refl Q)).trans
    (voronoi_line_score_bound V P Q B hcap)
  rw [hQ] at h
  apply le_trans (Nat.mul_le_mul_left 2 h)
  rw [← Nat.mul_assoc, Nat.mul_comm (2*l)]
  exact Nat.div_mul_le_self _ _
