import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkCliqueTwoRootConcentrationPenalty
import AFTD.Kb.Tcs.SimpleWalkDensePendantSpliceGainBound
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex

/-!
# simple_walk_dense_clique_two_root_pendant_splice

Topic: graphs   Node: efb690db6f3a

Provenance: helper lemma. Directed hitting times and distance layers for OP-2435, arXiv:2611.34295, section 3.

For p≥4 and 1≤a≤b with a+b+1≤binom(p,2), two pendant paths anywhere on a p-clique have strictly smaller index than the single path of length a+b on that clique. Concentrate at the second root, then use the strict quantitative gain.
-/

open Finset

theorem simple_walk_dense_clique_two_root_pendant_splice
    (a b p : ℕ) (r s : Fin p) (ha : 1 ≤ a) (hab : a ≤ b) (hp : 4 ≤ p)
    (hm : a+b+1 ≤ p.choose 2) :
    simple_walk_hitting_time_index (tree_attach_pendant_path a
      (tree_attach_pendant_path b (⊤ : SimpleGraph (Fin p)) s) (.inr r)) <
    simple_walk_hitting_time_index (tree_attach_pendant_path (a+b) (⊤ : SimpleGraph (Fin p)) s) := by
  let G : SimpleGraph (Fin p) := ⊤
  let M : ℚ := (G.edgeFinset.card+(a+b) : ℕ)
  let T : ℚ := (a : ℚ)+b
  have hpQ : (4 : ℚ) ≤ p := by exact_mod_cast hp
  have hpQ' : (0 : ℚ) < p := by linarith only [hpQ]
  have hT : 2 ≤ T := by dsimp [T]; exact_mod_cast (show 2 ≤ a+b by omega)
  have hEdge : G.edgeFinset.card = p.choose 2 := by
    change (⊤ : SimpleGraph (Fin p)).edgeFinset.card = _
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
  letI : Nonempty (Fin p) := ⟨r⟩
  have hgm : a+b+1 ≤ G.edgeFinset.card := hEdge ▸ hm
  have hgain := simple_walk_dense_pendant_splice_gain_bound a b p G s ha hab (by omega) SimpleGraph.connected_top hgm
  have hpen := simple_walk_clique_two_root_concentration_penalty a b p r s ha (ha.trans hab)
  dsimp only at hpen
  have hcoef : 4+2*(M+T)/(p : ℚ) < ((p : ℚ)-1)*(2*T+1) := by
    have h1 : T ≤ (p : ℚ)*(p-1)/2 := by
      dsimp only [T]
      rw [← Nat.cast_choose_two]
      exact_mod_cast (show a+b ≤ p.choose 2 by omega)
    have hM : M=(p : ℚ)*(p-1)/2+T := by
      dsimp only [M,T]; rw [hEdge]; push_cast; rw [Nat.cast_choose_two]
    have hs : 2*(M+T)/(p : ℚ) ≤ 3*((p : ℚ)-1) := by
      apply (div_le_iff₀ hpQ').2; linarith only [hM,h1]
    have prod := mul_le_mul_of_nonneg_left (show (5 : ℚ) ≤ 2*T+1 by linarith only [hT])
      (show 0 ≤ (p : ℚ)-1 by linarith only [hpQ])
    linarith only [hs,prod,hpQ]
  have haph : (0 : ℚ) < a := by exact_mod_cast ha
  have hbph : (0 : ℚ) < b := by exact_mod_cast (ha.trans hab)
  have hgap := mul_lt_mul_of_pos_left hcoef (mul_pos haph hbph)
  dsimp only [T,M] at hgap
  push_cast at hgain hpen hgap
  dsimp only [G] at hgain hgap
  simp only [add_assoc] at hpen hgap
  linarith only [hgap,hgain,hpen]
