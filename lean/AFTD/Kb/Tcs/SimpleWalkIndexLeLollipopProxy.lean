import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkIndexLeLollipopProxyWithDeficit
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex

/-!
# simple_walk_index_le_lollipop_proxy

Topic: graphs   Node: e241a9a7fdcd

Provenance: helper lemma. Directed hitting times and distance layers for OP-2435, arXiv:2611.34295, section 3.

Specializing the density and diameter upper bound to zero diameter deficit yields a fourth-order approximation valid for all connected graphs in the given density range.
-/

open Finset

theorem simple_walk_index_le_lollipop_proxy (n p t : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hc : G.Connected) (hp : 1 ≤ p) (hnpt : n=p+t)
    (hfit : p.choose 2+t ≤ G.edgeFinset.card) (hmx : G.edgeFinset.card ≤ p.choose 2+n) :
    simple_walk_hitting_time_index G ≤ (p.choose 2 : ℕ)*
      ((p : ℚ)*t*(t+1)+(t : ℚ)*((t : ℚ)^2-1)/3)+2*(n : ℚ)^4 := by
  simpa using simple_walk_index_le_lollipop_proxy_with_deficit n p t 0 G hc hp hnpt hfit hmx
    (Nat.zero_le _) (Or.inl rfl)
