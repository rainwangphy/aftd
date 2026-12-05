import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkIndexLeLollipopProxyWithDeficit
import AFTD.Kb.Tcs.LollipopProxyLeadingError
import AFTD.Kb.Tcs.LollipopLeadingPolynomialScaled
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex

/-!
# simple_walk_near_maximal_index_diameter_penalty

Topic: graphs   Node: ffa14948268f

Provenance: helper lemma. Near-extremal graph structure for OP-2435, arXiv:2611.34295, section 3, and the fixed-size distance comparison in https://arxiv.org/html/2411.13439v1, section 4.

A connected graph with index at least cn⁵−n⁴ pays a diameter deficit bounded by m(p−1)s(s+1)≤7n⁴/2 at its matched edge density.
-/

open Finset

theorem simple_walk_near_maximal_index_diameter_penalty (n p t s : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hc : G.Connected) (hp : 1 ≤ p) (hnt : n=p+t)
    (hfit : p.choose 2+t ≤ G.edgeFinset.card) (hmx : G.edgeFinset.card ≤ p.choose 2+n)
    (hs : s ≤ t) (hcap : ∀ x y : Fin n, G.dist x y ≤ t-s+1)
    (hnear : ((51:ℝ)/3125+7*Real.sqrt 21/6250)*(n:ℝ)^5-(n:ℝ)^4 ≤ (simple_walk_hitting_time_index G:ℝ)) :
    (G.edgeFinset.card:ℝ)*((p:ℝ)-1)*s*(s+1) ≤ 7*(n:ℝ)^4/2 := by
  have h := simple_walk_index_le_lollipop_proxy_with_deficit n p t s G hc hp hnt hfit hmx hs (Or.inr hcap)
  have hR : (simple_walk_hitting_time_index G:ℝ)+(G.edgeFinset.card:ℝ)*((p:ℝ)-1)*s*(s+1) ≤
      (p.choose 2:ℝ)*((p:ℝ)*t*(t+1)+(t:ℝ)*((t:ℝ)^2-1)/3)+2*(n:ℝ)^4 := by exact_mod_cast h
  have hpt : (n:ℝ)=(p:ℝ)+t := by exact_mod_cast hnt
  have hErr := (lollipop_proxy_leading_error p t hp).2
  have hscale := (lollipop_leading_polynomial_scaled (n:ℝ) p
    (by exact_mod_cast (show 0<n by omega)) (by positivity) (by exact_mod_cast (show p≤n by omega))).1
  try dsimp only at hErr
  try dsimp only at hscale
  rw [← hpt] at hErr
  have ht : (n:ℝ)-(p:ℝ)=t := by linarith only [hpt]
  rw [ht] at hscale
  linarith only [hnear,hR,hErr,hscale,show 0 ≤ (n:ℝ)^3*((p:ℝ)-(1+Real.sqrt 21)/10*n)^2 by positivity]
