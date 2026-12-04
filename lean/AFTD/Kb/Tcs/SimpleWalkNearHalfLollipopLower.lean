import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkPendantIndexCorePathLower
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex

/-!
# simple_walk_near_half_lollipop_lower

Topic: graphs   Node: db8e7934b06b

Provenance: helper lemma. Directed hitting-time analysis for OP-2435, arXiv:2611.34295.

For n=p+t≥8 and clique order p differing by at most one from the path length t, the lollipop has hitting-time index at least n⁵/256.
-/

open Finset

theorem simple_walk_near_half_lollipop_lower (n p t : ℕ) (r : Fin p)
    (hn : 8 ≤ n) (hpt : p+t=n) (h₁ : t ≤ p+1) (h₂ : p ≤ t+1) :
    (n : ℚ)^5/256 ≤ simple_walk_hitting_time_index (tree_attach_pendant_path t (⊤ : SimpleGraph (Fin p)) r) := by
  letI : Nonempty (Fin p) := ⟨r⟩
  have h := simple_walk_pendant_index_core_path_lower (⊤ : SimpleGraph (Fin p)) r t SimpleGraph.connected_top
  rw [Fintype.card_fin, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.cast_choose_two] at h
  apply le_trans _ h
  have hp : 7*(n : ℚ)/16 ≤ p := by
    have : 7*n ≤ 16*p := by omega
    exact (div_le_iff₀ (by norm_num)).2 (by exact_mod_cast (show 7*n ≤ p*16 by omega))
  have hpm : (n : ℚ)/3 ≤ (p : ℚ)-1 := by
    have : n+3 ≤ 3*p := by omega
    have hh : (n : ℚ)+3 ≤ 3*(p : ℚ) := by exact_mod_cast this
    linarith
  have ht : 7*(n : ℚ)/16 ≤ t := by
    have : 7*n ≤ 16*t := by omega
    exact (div_le_iff₀ (by norm_num)).2 (by exact_mod_cast (show 7*n ≤ t*16 by omega))
  have ht1 : (n : ℚ)/2 ≤ (t : ℚ)+1 := by
    have : n ≤ 2*(t+1) := by omega
    have hh : (n : ℚ) ≤ 2*((t : ℚ)+1) := by exact_mod_cast this
    linarith
  have prod : (7*(n : ℚ)/16)*(7*(n : ℚ)/16)*((n : ℚ)/3)*(7*(n : ℚ)/16)*((n : ℚ)/2) ≤
      (p : ℚ)*p*(p-1)*t*(t+1) := by
    have hpn : 0 ≤ (p : ℚ)-1 := (by positivity : (0 : ℚ) ≤ n/3).trans hpm
    gcongr <;> positivity
  nlinarith only [prod,show 0 ≤ (n : ℚ)^5 by positivity]
