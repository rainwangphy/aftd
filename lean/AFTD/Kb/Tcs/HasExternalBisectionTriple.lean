import AFTD.Prelude
import AFTD.Kb.Tcs.IsExternalBisection

/-!
# has_external_bisection_triple

Topic: graphs   Node: c1c13d8477d4

Provenance: helper lemma. OP-3848, the proposed external bisection triple question. Definition for the question.

There exist three external bisections of G, with repetitions allowed, such that each edge has ends in different classes in at least two of them. Equivalently at most one index leaves each edge uncut.
-/

/-- There exist three external bisections of G, with repetitions allowed, such that each edge has ends in different classes in at least two of them. Equivalently at most one index leaves each edge uncut. -/
def has_external_bisection_triple {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ f : Fin 3 → V → Bool, (∀ i, is_external_bisection G (f i)) ∧
    ∀ x y, G.Adj x y → ∀ i j, f i x = f i y → f j x = f j y → i = j
