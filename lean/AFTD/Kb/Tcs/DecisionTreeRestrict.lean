import AFTD.Prelude
import AFTD.Kb.Tcs.DecisionTree

/-!
# DecisionTree.restrict

Topic: complexity_basics   Node: 839e3d0bdc36

Provenance: formalization of a published result. Source: arXiv:2612.04325, Section 3, above Lemma 4

Restricts a deterministic decision tree on $n$ variables by fixing variable $x_i$ to bit $b$, skipping each query to $x_i$ by following the corresponding branch.
-/

/-- Restricts a decision tree by fixing variable x_i to b, replacing any branch on i with its corresponding child. -/
def DecisionTree.restrict {n : ℕ} (T : DecisionTree n) (i : Fin n) (b : Bool) : DecisionTree n := match T with
  | .leaf val => .leaf val
  | .branch j lo hi =>
    if i = j then
      if b then hi.restrict i b else lo.restrict i b
    else
      .branch j (lo.restrict i b) (hi.restrict i b)
