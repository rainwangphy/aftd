import AFTD.Prelude
import AFTD.Kb.Tcs.BooleanEdgeCost
import AFTD.Kb.Tcs.ExternalProfileGraph
import AFTD.Kb.Tcs.IsExternalBisection
import AFTD.Kb.Physics.BipartiteFrustration
import AFTD.Kb.Tcs.IsBridgelessGraph
import AFTD.Kb.Tcs.Op2378PetersenGraph
import AFTD.Kb.Tcs.CubicExternalBisectionLinearLadderObstruction

/-!
# cubic_external_bisection_linear_lower

Topic: graphs   Node: 2f3cf905cf4f

Provenance: original. Related work: OP-4039, proposed here. Theorem 1.12 of arXiv:2612.24444 classifies existence. The proof of Theorem 10.1 there uses sign propagation through pairs of vertices in a rooted shore. Here three long ladders end at two common vertices, giving a bridgeless graph and a quantitative penalty for balance.

For every pair of natural numbers N ≥ 18 and r ≥ 3 there is a natural number n ≤ N and a simple graph H on Fin n with decidable adjacency satisfying external_profile_graph H r. Its bipartite frustration is exactly three. There exists a Boolean labeling f satisfying is_external_bisection H f. Every such labeling satisfies N ≤ 6 times boolean_edge_cost H f plus 17. The eligibility predicate requires connectivity, no bridges, degree three everywhere, exclusion of the exceptional graph on ten vertices up to isomorphism and bipartite frustration at most r. Bipartite frustration minimizes the number of monochromatic edges over Boolean vertex labelings. An external bisection has equal class sizes and at most one same-color neighbor per vertex.
-/

theorem cubic_external_bisection_linear_lower (N r : ℕ) (hN : 18 ≤ N) (hr : 3 ≤ r) :
    ∃ n : ℕ, n ≤ N ∧ ∃ (H : SimpleGraph (Fin n)) (d : DecidableRel H.Adj),
      @external_profile_graph n H d r ∧ @bipartite_frustration _ _ _ H d = 3 ∧
      (∃ f, is_external_bisection H f) ∧
      ∀ f, is_external_bisection H f → N ≤ 6 * @boolean_edge_cost _ _ _ H d f + 17 := by
  let h := 2*((N-6)/12)-1
  have hp : h%2 = 1 := by unfold h; omega
  have hs : 6 + 6*(h+1) ≤ N := by unfold h; omega
  have hu : N ≤ 6*(h+1)+17 := by unfold h; omega
  obtain ⟨H,d,⟨c,b,g,o,t⟩,q,x,f⟩ := cubic_external_bisection_linear_ladder_obstruction h hp
  refine ⟨_,hs,H,d,⟨c,b,g,o,t.trans hr⟩,q,x,?_⟩
  intro a ha
  have := f a ha
  omega
