import AFTD.Prelude

/-!
# is_external_bisection

Topic: graphs   Node: 03487269cf08

Provenance: helper lemma. OP-3848, the proposed external bisection triple question. Definition for the question.

A Boolean vertex labeling partitions the vertices into two equally large classes, each inducing a graph of maximum degree at most one.
-/

/-- A Boolean vertex labeling partitions the vertices into two equally large classes, each inducing a graph of maximum degree at most one. -/
def is_external_bisection {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → Bool) : Prop :=
  2 * (Finset.univ.filter fun v => f v = true).card = Fintype.card V ∧
  ∀ x y z, G.Adj x y → G.Adj x z → f x = f y → f x = f z → y = z
