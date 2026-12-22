import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol

/-!
# rw_cake_queries_le

Topic: fair_division   Node: 1a03ed17f8f5

Provenance: formalization of a published result. Source: Robertson-Webb query model as in A Deterministic Polynomial-Query Protocol for Envy-Free Cake Cutting, arXiv:2611.30002, and Aziz and Mackenzie, arXiv:1604.03655

The protocol asks at most T queries on every run: every path of the decision tree from the root has at most T Eval and Cut nodes, for all possible answers.
-/

def rw_cake_queries_le {n : ℕ} : ℕ → RwCakeProtocol n → Prop
  | _, .leaf _ _ _ => True
  | 0, .eval _ _ _ _ => False
  | 0, .cut _ _ _ _ => False
  | T + 1, .eval _ _ _ next => ∀ r, rw_cake_queries_le T (next r)
  | T + 1, .cut _ _ _ next => ∀ r, rw_cake_queries_le T (next r)
