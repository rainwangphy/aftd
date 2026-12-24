import AFTD.Prelude
import AFTD.Kb.Tcs.TokenSlideStep

/-!
# token_slide_reachable

Topic: graphs   Node: 602d91e7a2b5

Provenance: formalization of a published result. Source: arXiv:2612.35252 Sec. 2

An independent set J is reachable from independent set I by token sliding in G if there is a finite sequence of token-slide steps transforming I into J.
-/

/-- Reachability under the token sliding reconfiguration rule. -/
def token_slide_reachable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (I J : Finset V) : Prop := Relation.ReflTransGen (token_slide_step G) I J
