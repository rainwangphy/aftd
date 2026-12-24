import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsCactus
import AFTD.Kb.Tcs.TokenSlideReachable
import AFTD.Kb.Tcs.TokenSlideStep

/-!
# op_4310_token_sliding_cactus_refl

Topic: graphs   Node: 3dc11c4bd1c1

Provenance: helper lemma. arXiv:2612.35252, Section 2

Token-slide reachability on any cactus graph G is reflexive on independent sets: for any independent set I of G, I is reachable from itself in zero steps (token_slide_reachable G I I).
-/

/-- Token-slide reachability on a cactus graph is reflexive on independent sets. -/
theorem op_4310_token_sliding_cactus_refl {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (hG : simple_graph_is_cactus G) (I : Finset V) (hI : G.IsIndepSet (I : Set V)) :
    token_slide_reachable G I I := by
  exact Relation.ReflTransGen.refl
