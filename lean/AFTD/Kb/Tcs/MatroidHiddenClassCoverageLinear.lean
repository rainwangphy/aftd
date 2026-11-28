import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidIndepQueryTree
import AFTD.Kb.Tcs.MatroidIndepQueryTreeDepth
import AFTD.Kb.Tcs.MatroidIndepQueryTreeEval

/-!
# matroid_hidden_class_coverage_linear

Topic: algorithms   Node: 1629b6372664

Provenance: helper lemma. https://arxiv.org/abs/2611.23624, Section 3 and the open deterministic decision question OP-1998.

There is one constant C such that for n points and any k at least two, a deterministic binary query tree of depth at most Cn decides if every point is colored. Every color is used, and a query answers true exactly when it contains at most one entire color class. Color names and the assignment are hidden.
-/

noncomputable def matroid_hidden_class_coverage_linear : Prop := ∃ C : ℕ, ∀ n k : ℕ, 2 ≤ k →
    ∃ T : MatroidIndepQueryTree (Fin n), T.depth ≤ C*n ∧
      ∀ (g : Fin n → Option (Fin k)) (o : Finset (Fin n) → Bool),
        (∀ c, ∃ x, g x = some c) →
        (∀ Q, o Q = true ↔ Set.Subsingleton {c : Fin k | ∀ x, g x = some c → x ∈ Q}) →
        (T.eval o = true ↔ ∀ x, g x ≠ none)
