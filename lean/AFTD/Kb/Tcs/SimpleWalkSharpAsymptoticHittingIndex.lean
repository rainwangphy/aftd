import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkIndexLeSharpQuinticWithDensityPenalty
import AFTD.Kb.Tcs.SimpleWalkRoundedLollipopSharpQuinticLower
import AFTD.Kb.Tcs.LollipopEdgeDensityParameter
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex

/-!
# simple_walk_sharp_asymptotic_hitting_index

Topic: graphs   Node: 3edef529c195

Provenance: helper lemma. Directed hitting times and distance layers for OP-2435, arXiv:2611.34295, section 3.

The largest index over all connected n-vertex graphs is cn⁵+O(n⁴), with c=51/3125+7√21/6250. Every graph is at most cn⁵+5n⁴/2 and one lollipop is at least cn⁵−n⁴.
-/

open Finset

theorem simple_walk_sharp_asymptotic_hitting_index (n : ℕ) (hn : 1 ≤ n) :
    let c := (51:ℝ)/3125+7*Real.sqrt 21/6250
    (∀ G : SimpleGraph (Fin n), G.Connected →
      (simple_walk_hitting_time_index G : ℝ) ≤ c*(n:ℝ)^5+5*(n:ℝ)^4/2) ∧
    ∃ (p : ℕ) (r : Fin p), 1 ≤ p ∧ p ≤ n ∧ c*(n:ℝ)^5-(n:ℝ)^4 ≤
      (simple_walk_hitting_time_index (tree_attach_pendant_path (n-p) (⊤ : SimpleGraph (Fin p)) r) : ℝ) := by
  classical
  constructor
  · intro G hc
    have hm0 := hc.card_vert_le_card_edgeSet_add_one
    have hm1 := G.card_edgeFinset_le_card_choose_two
    rw [Fintype.card_fin] at hm1
    have hlow : n ≤ G.edgeFinset.card+1 := by simpa only [Nat.card_eq_fintype_card,Fintype.card_fin,SimpleGraph.edgeFinset_card] using hm0
    obtain ⟨p,hp,hpn,hfit,hmx⟩ := lollipop_edge_density_parameter n G.edgeFinset.card hn hlow hm1
    have h := simple_walk_index_le_sharp_quintic_with_density_penalty n p (n-p) G hc hp (by omega) hfit hmx
    try dsimp only at h
    try dsimp only
    linarith only [h, show 0 ≤ (n:ℝ)^3*((p:ℝ)-(1+Real.sqrt 21)/10*n)^2 by positivity]
  · obtain ⟨p,r,hp,hpn,_,h⟩ := simple_walk_rounded_lollipop_sharp_quintic_lower n hn
    exact ⟨p,r,hp,hpn,h⟩
