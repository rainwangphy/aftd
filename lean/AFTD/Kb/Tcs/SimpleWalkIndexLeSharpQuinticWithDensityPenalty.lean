import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkIndexLeLollipopProxy
import AFTD.Kb.Tcs.LollipopProxyLeadingError
import AFTD.Kb.Tcs.LollipopLeadingPolynomialScaled
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex

/-!
# simple_walk_index_le_sharp_quintic_with_density_penalty

Topic: graphs   Node: d55d37af3832

Provenance: helper lemma. Directed hitting times and distance layers for OP-2435, arXiv:2611.34295, section 3.

At the clique order matched to a graph’s edge count, the universal quintic bound loses at least n³(p−(1+√21)n/10)²/20, up to a fourth-order error.
-/

open Finset

theorem simple_walk_index_le_sharp_quintic_with_density_penalty (n p t : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hc : G.Connected) (hp : 1 ≤ p) (hnt : n=p+t)
    (hfit : p.choose 2+t ≤ G.edgeFinset.card) (hmx : G.edgeFinset.card ≤ p.choose 2+n) :
    let a := (1+Real.sqrt 21)/10
    let c := 51/3125+7*Real.sqrt 21/6250
    (simple_walk_hitting_time_index G : ℝ)+(n : ℝ)^3*((p : ℝ)-a*n)^2/20 ≤ c*(n : ℝ)^5+5*(n : ℝ)^4/2 := by
  have hQ := simple_walk_index_le_lollipop_proxy n p t G hc hp hnt hfit hmx
  have hR : (simple_walk_hitting_time_index G : ℝ) ≤ (p.choose 2 : ℝ)*
      ((p : ℝ)*t*(t+1)+(t : ℝ)*((t : ℝ)^2-1)/3)+2*(n : ℝ)^4 := by exact_mod_cast hQ
  have hpt : (n : ℝ)=(p : ℝ)+t := by exact_mod_cast hnt
  have hErr := (lollipop_proxy_leading_error p t hp).2
  have hscale := (lollipop_leading_polynomial_scaled (n : ℝ) p
    (by exact_mod_cast (show 0 < n by omega)) (by positivity) (by exact_mod_cast (show p ≤ n by omega))).1
  try dsimp only at hErr
  try dsimp only at hscale
  try dsimp only
  rw [← hpt] at hErr
  have ht : (n : ℝ)-(p : ℝ)=t := by linarith only [hpt]
  rw [ht] at hscale
  linarith only [hErr,hscale,hR]
