import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkDensePendantCoreHitUpper
import AFTD.Kb.Tcs.SimpleWalkPendantCliqueCompletionGain
import AFTD.Kb.Tcs.Order
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex

/-!
# simple_walk_completing_dense_macroscopic_pendant_core_improves_index

Topic: graphs   Node: 808389a7250f

Provenance: helper lemma. Directed hitting times and distance layers for OP-2435, arXiv:2611.34295, section 3.

For p≥300 and p/2≤t≤2p, completing any incomplete p-vertex core with maximum missing degree at most p/4 strictly increases the index of the graph with a t-vertex path attached at any chosen core vertex.
-/

open Finset

theorem simple_walk_completing_dense_macroscopic_pendant_core_improves_index
    (p t : ℕ) (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] (r : Fin p) (hc : G.Connected)
    (hp : 300 ≤ p) (hlo : p ≤ 2*t) (hhi : t ≤ 2*p) (hmissing : G.edgeFinset.card < p.choose 2)
    (hdeg : ∀ x, p ≤ G.degree x+p/4+1) :
    simple_walk_hitting_time_index (tree_attach_pendant_path t G r) <
      simple_walk_hitting_time_index (tree_attach_pendant_path t (⊤ : SimpleGraph (Fin p)) r) := by
  classical
  let Δ := Gᶜ.edgeFinset.card
  let q := min (p/4) Δ
  have hpart : G.edgeFinset.card+Δ=p.choose 2 := by
    change G.edgeFinset.card+Gᶜ.edgeFinset.card=_
    rw [← Finset.card_union_of_disjoint (SimpleGraph.disjoint_edgeFinset.mpr disjoint_compl_right),
      ← SimpleGraph.edgeFinset_sup, SimpleGraph.edgeFinset_card,← Nat.card_eq_fintype_card,sup_compl_eq_top]
    have hh : (⊤ : SimpleGraph (Fin p)).edgeFinset.card=p.choose 2 := by
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
    simpa only [SimpleGraph.edgeFinset_card,← Nat.card_eq_fintype_card] using hh
  have hd : 1 ≤ Δ := by omega
  have hq : 4*q ≤ p := by dsimp only [q]; omega
  have hqD : q ≤ Δ := min_le_right _ _
  have hdegq (x : Fin p) : p ≤ G.degree x+q+1 := by
    have h := Gᶜ.degree_le_card_edgeFinset x
    rw [G.degree_compl,Fintype.card_fin] at h
    change p-1-G.degree x ≤ Δ at h
    have := hdeg x
    dsimp only [q]; omega
  have he : t ≤ G.edgeFinset.card := by
    have hs := sum_le_sum (s := (univ : Finset (Fin p))) (fun v _ =>
      show 4 ≤ G.degree v by have := hdegq v; omega)
    rw [G.sum_degrees_eq_twice_card_edges] at hs
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hs
    omega
  let B : ℚ := 4*(q:ℚ)+23
  have hH (x y : Fin p) (_ : x≠y) :
      simple_walk_mean_hit (tree_attach_pendant_path t G r) (.inr x) (.inr y) ≤ (p:ℚ)-1+B := by
    have h := simple_walk_dense_pendant_core_hit_upper p t q G r x y hc (by omega) (by omega) hhi hq hdegq
    dsimp only [B]; linarith only [h]
  have hgain := simple_walk_pendant_clique_completion_gain p t G r hc (by omega) he B (by dsimp [B]; positivity) hH
  have hdQ : (1:ℚ) ≤ Δ := by exact_mod_cast hd
  have hpQ : (300:ℚ) ≤ p := by exact_mod_cast hp
  have hB : B ≤ 27*(Δ:ℚ) := by
    have hj : (q:ℚ) ≤ Δ := by exact_mod_cast hqD
    dsimp only [B]; linarith only [hj,hdQ]
  have h₂ : (p:ℚ)/2 ≤ t := by
    have hh : (p:ℚ) ≤ 2*t := by exact_mod_cast hlo
    linarith only [hh]
  have h₃ : (t:ℚ) ≤ 2*p := by exact_mod_cast hhi
  have hsm := mul_self_le_mul_self (show 0 ≤ (p:ℚ)/2 by positivity) h₂
  have h₄ : (p:ℚ)^3/4 ≤ (p:ℚ)*t*(t+1) := by
    have hh := mul_le_mul_of_nonneg_left hsm (show 0 ≤ (p:ℚ) by positivity)
    nlinarith only [hh,show 0 ≤ (p:ℚ)*t by positivity]
  have h₅ : (p:ℚ)*t+(p:ℚ)^2/2 ≤ 5*(p:ℚ)^2/2 := by
    linarith only [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (p:ℚ) by positivity)]
  have hloss := mul_le_mul hB h₅ (show 0 ≤ (p:ℚ)*t+(p:ℚ)^2/2 by positivity) (show 0 ≤ 27*(Δ:ℚ) by positivity)
  have hlu := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ (Δ:ℚ) by positivity)
  have hgap : 27*(Δ:ℚ)*(5*(p:ℚ)^2/2) < (Δ:ℚ)*((p:ℚ)^3/4) := by
    have hh := mul_pos (show 0 < (Δ:ℚ)*(p:ℚ)^2 by positivity) (show 0 < (p:ℚ)-270 by linarith only [hpQ])
    nlinarith only [hh]
  have hed : (G.edgeFinset.card:ℚ)+(Δ:ℚ)=(p.choose 2:ℚ) := by exact_mod_cast hpart
  dsimp only at hgain
  rw [show (p.choose 2:ℚ)-(G.edgeFinset.card:ℚ)=(Δ:ℚ) by linarith only [hed]] at hgain
  linarith only [hgain,hloss,hlu,hgap]
