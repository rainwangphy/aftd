import AFTD.Prelude
import AFTD.Kb.Physics.BipartiteFrustration
import AFTD.Kb.Tcs.Op2378PetersenGraph
import AFTD.Kb.Tcs.IsBridgelessGraph

/-!
# external_profile_graph

Topic: graphs   Node: 4203db3c48bf

Provenance: helper lemma. OP-4039, proposed here. Theorem 1.12 of arXiv:2612.24444 yields existence in the bridgeless class with one order-ten exception. The proposed quantitative question asks how many edges must be left uncut relative to unrestricted frustration.

A graph on n numbered vertices is eligible at budget r if it is connected, bridgeless and cubic, is not isomorphic to the exceptional graph formed by a pentagon, a pentagram and their five corresponding spokes, and has bipartite frustration at most r.
-/

/-- A graph on n numbered vertices is eligible at budget r if it is connected, bridgeless and cubic, is not isomorphic to the exceptional graph formed by a pentagon, a pentagram and their five corresponding spokes, and has bipartite frustration at most r. -/
def external_profile_graph {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (r : ℕ) : Prop :=
  G.Connected ∧ is_bridgeless_graph G ∧ (∀ v, G.degree v = 3) ∧
    ¬ Nonempty (G ≃g op_2378_petersen_graph) ∧ bipartite_frustration G ≤ r
