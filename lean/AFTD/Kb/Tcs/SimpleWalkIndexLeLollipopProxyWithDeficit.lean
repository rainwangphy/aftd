import AFTD.Prelude
import AFTD.Kb.Tcs.GraphOrderedDistanceSumLeLollipopWithDeficit
import AFTD.Kb.Tcs.SimpleWalkMeanHitLeVolumeMulDist
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.SimpleWalkMeanHit

/-!
# simple_walk_index_le_lollipop_proxy_with_deficit

Topic: graphs   Node: fcf307c0a260

Provenance: helper lemma. Directed hitting times and distance layers for OP-2435, arXiv:2611.34295, section 3.

In the edge-density range binom(p,2)+t≤m≤binom(p,2)+n for n=p+t, the leading lower bound for that lollipop plus 2n⁴ bounds every graph index. Use the ordered distance envelope and the edge-volume hitting bound.
-/

open Finset

private theorem simple_walk_index_le_edges_mul_ordered_dist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) :
    simple_walk_hitting_time_index G ≤ (G.edgeFinset.card : ℚ)*(∑ x : V, ∑ y : V, (G.dist x y : ℚ)) := by
  have hp (x y : V) : max (simple_walk_mean_hit G x y) (simple_walk_mean_hit G y x) ≤
      2*(G.edgeFinset.card : ℚ)*(G.dist x y : ℚ) := by
    apply max_le (simple_walk_mean_hit_le_volume_mul_dist G hc x y)
    rw [SimpleGraph.dist_comm (G := G) (u := x) (v := y)]
    exact simple_walk_mean_hit_le_volume_mul_dist G hc y x
  have hs := sum_le_sum (s := (univ : Finset V)) (fun x _ =>
    sum_le_sum (s := (univ : Finset V)) (fun y _ => hp x y))
  simp only [← Finset.mul_sum] at hs
  unfold simple_walk_hitting_time_index; linarith only [hs]

theorem simple_walk_index_le_lollipop_proxy_with_deficit (n p t s : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hc : G.Connected) (hp : 1 ≤ p) (hnpt : n=p+t)
    (hfit : p.choose 2+t ≤ G.edgeFinset.card) (hmx : G.edgeFinset.card ≤ p.choose 2+n)
    (hs : s ≤ t) (hcap : s=0 ∨ ∀ x y : Fin n, G.dist x y ≤ t-s+1) :
    simple_walk_hitting_time_index G+(G.edgeFinset.card:ℚ)*((p:ℚ)-1)*s*(s+1) ≤ (p.choose 2 : ℕ)*
      ((p : ℚ)*t*(t+1)+(t : ℚ)*((t : ℚ)^2-1)/3)+2*(n : ℚ)^4 := by
  let m := G.edgeFinset.card
  change p.choose 2+t ≤ m at hfit
  change m ≤ p.choose 2+n at hmx
  let m₀ : ℚ := (p.choose 2 : ℕ)
  let E : ℚ := (p : ℚ)*t*(t+1)+(t : ℚ)*((t : ℚ)^2-1)/3
  let D : ℚ := (p : ℚ)*(p-1)+2*(p-1)*t
  let X := ((p:ℚ)-1)*s*(s+1)
  have henv := graph_ordered_distance_sum_le_lollipop_with_deficit n p t s G hc hp hnpt hfit hs hcap
  have henv' : (∑ x : Fin n, ∑ y : Fin n, (G.dist x y : ℚ))+X ≤ D+E := by
    dsimp only [D,E,X]; linarith only [henv]
  have hG := simple_walk_index_le_edges_mul_ordered_dist G hc
  have hM := mul_le_mul_of_nonneg_left henv' (show 0 ≤ (m:ℚ) by positivity)
  change simple_walk_hitting_time_index G ≤ (m:ℚ)*_ at hG
  have hu : simple_walk_hitting_time_index G+(m:ℚ)*X ≤ (m:ℚ)*(D+E) := by linarith only [hG,hM]
  have hQ : (n : ℚ)=(p : ℚ)+t := by exact_mod_cast hnpt
  have hpos : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hE : E ≤ (n : ℚ)^3 := by
    have he1 := mul_le_mul_of_nonneg_left (show (t : ℚ)+1 ≤ n by linarith only [hQ,hpos])
      (show 0 ≤ (p : ℚ)*t by positivity)
    have he2 := mul_nonneg (sq_nonneg (t : ℚ)) (show 0 ≤ (p : ℚ) by positivity)
    dsimp only [E]
    rw [hQ] at he1 ⊢
    nlinarith only [he1,he2,show 0 ≤ (p : ℚ)^3 by positivity, show 0 ≤ (p : ℚ)^2*t by positivity,
      show 0 ≤ (t : ℚ)^3 by positivity,show 0 ≤ (t : ℚ) by positivity]
  have hD : D ≤ (n : ℚ)^2 := by
    dsimp only [D]; rw [hQ]
    nlinarith only [sq_nonneg (t : ℚ),show 0 ≤ (p : ℚ) by positivity,show 0 ≤ (t : ℚ) by positivity]
  have hm1 := G.card_edgeFinset_le_card_choose_two
  rw [Fintype.card_fin] at hm1
  have hm : (m : ℚ) ≤ (n : ℚ)^2 := by
    have hh : (m : ℚ) ≤ (n.choose 2 : ℕ) := by exact_mod_cast hm1
    rw [Nat.cast_choose_two] at hh
    nlinarith only [hh,sq_nonneg (n : ℚ),show 0 ≤ (n : ℚ) by positivity]
  have hmx' : (m : ℚ)-m₀ ≤ (n : ℚ) := by
    have hh : (m : ℚ) ≤ m₀+n := by dsimp only [m₀]; exact_mod_cast hmx
    linarith only [hh]
  have hmn : 0 ≤ (m : ℚ)-m₀ := by
    have hh : m₀ ≤ (m : ℚ) := by dsimp only [m₀]; exact_mod_cast (show p.choose 2 ≤ m by omega)
    linarith only [hh]
  have he := mul_le_mul hE hmx' hmn (show 0 ≤ (n : ℚ)^3 by positivity)
  have hd := mul_le_mul hD hm (show 0 ≤ (m : ℚ) by positivity) (sq_nonneg (n : ℚ))
  dsimp only [X] at hu
  change simple_walk_hitting_time_index G+(m:ℚ)*((p:ℚ)-1)*s*(s+1) ≤ m₀*E+2*(n : ℚ)^4
  linarith only [hu,he,hd]
