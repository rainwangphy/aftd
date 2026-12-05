import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkRootedSpliceGain
import AFTD.Kb.Tcs.HittingSpliceSparseDensityPolynomialMargin
import AFTD.Kb.Tcs.HittingSplicePathPairSwitchTangentLower
import AFTD.Kb.Tcs.HittingSpliceMixedFiniteLowerBound
import AFTD.Kb.Tcs.SimpleWalkRootedSpliceAsymptoticProfile
import AFTD.Kb.Tcs.SimpleWalkRootedSplicePathPositionDecomposition
import AFTD.Kb.Tcs.SimpleWalkMeanHitNonnegative
import AFTD.Kb.Tcs.HittingSplicePathPairGain
import AFTD.Kb.Tcs.SimpleWalkMeanHit

/-!
# simple_walk_rooted_splice_gain_pos_of_sparse_arms

Topic: graphs   Node: f6c599d719c0

Provenance: helper lemma. step towards simple_walk_rooted_splice_sharp_density_dichotomy

For any connected simple graph G on Fin p (p ≥ 2) with root r, if |E(G)| ≤ 4(p - 1), then for all arm lengths 1 ≤ a ≤ b with |E(G)| ≤ a + b, the signed hitting-time index change simple_walk_rooted_splice_gain G r a b is strictly positive.
-/

open Finset SpliceFinite SpliceMargin

/-- In the sparse-arm regime where the core has at most 4(p-1) edges and at most a+b edges, joining two rooted pendant paths of lengths 1 ≤ a ≤ b strictly increases the random-walk hitting-time index. -/
theorem simple_walk_rooted_splice_gain_pos_of_sparse_arms (p : ℕ) (hp : 2 ≤ p)
    (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] (hc : G.Connected) (r : Fin p)
    (hm_sparse : G.edgeFinset.card ≤ 4 * (p - 1))
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (h_arms : G.edgeFinset.card ≤ a + b) :
    0 < simple_walk_rooted_splice_gain G r a b := by
  classical
  letI : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr hp
  let m := G.edgeFinset.card
  have hm : 0 < m := by
    obtain ⟨v,hv⟩ := hc.preconnected.exists_adj_of_nontrivial r
    exact card_pos.mpr ⟨s(r,v),by simpa using hv⟩
  have hm' : (0:ℚ) < m := by exact_mod_cast hm
  let t := a+b
  let H := simple_walk_mean_hit G
  let z (v : Fin p) := (H r v-H v r)/2+(t:ℚ)*(H r v+H v r)/(2*m)
  have hz (v) : 0 ≤ z v := by
    have hform : z v=H r v+((t:ℚ)-m)*(H r v+H v r)/(2*m) := by
      dsimp only [z]; field_simp [ne_of_gt hm']; ring
    rw [hform]
    have ho := simple_walk_mean_hit_nonnegative G hc r v
    have hi := simple_walk_mean_hit_nonnegative G hc v r
    exact add_nonneg ho (div_nonneg (mul_nonneg (sub_nonneg.mpr
      (show (m:ℚ) ≤ t by exact_mod_cast h_arms)) (add_nonneg ho hi)) (by positivity))
  let J := (univ : Finset (Fin p)).erase r
  have hJ : J.card=p-1 := by simp [J,card_erase_of_mem]
  have hsum := sum_le_sum (s:=J) (fun v hv => hitting_splice_mixed_finite_lower_bound m a b ha hab (z v) (hz v))
  rw [sum_const,nsmul_eq_mul,hJ] at hsum
  have hpath : (m:ℚ)/12*scaled m a b ≤ hitting_splice_path_pair_gain m t a := by
    have h := hitting_splice_path_pair_switch_tangent_lower m t a (by dsimp [t]; omega)
    rw [SplicePathLimits.baseline_form] at h
    dsimp only [t] at h ⊢
    push_cast at h
    dsimp [scaled]
    linarith only [h]
  have hpos := hitting_splice_sparse_density_polynomial_margin m a b (p-1) hm (by omega) ha hab h_arms hm_sparse
  have hdecomp := simple_walk_rooted_splice_path_position_decomposition G hc r a b ha (by omega) hm
  change simple_walk_rooted_splice_gain G r a b = hitting_splice_path_pair_gain m t a +
    ∑ v ∈ J, SpliceLine.mixed m t a (z v) at hdecomp
  rw [hdecomp]; exact lt_of_lt_of_le hpos (add_le_add hpath hsum)
