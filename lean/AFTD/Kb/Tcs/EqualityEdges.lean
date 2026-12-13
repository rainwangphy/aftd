import AFTD.Prelude
import AFTD.Kb.Tcs.ComparisonDecisionTree

/-!
# equalityEdges

Topic: algorithms   Node: 8333c2a6baa0

Provenance: formalization of a published result. Source: arXiv:2612.09448, Section 2

The set of unordered pairs {i, j} queried by comparison decision tree T whose equality comparison returned true along the execution on coloring chi.
-/

/-- The set of equality comparison edges queried along the execution of T on coloring chi. -/
def equalityEdges {n : ℕ} {β : Type} {C : Type*} [DecidableEq C] (T : ComparisonDecisionTree n β) (χ : Fin n → C) : Finset (Sym2 (Fin n)) := match T with
  | .leaf _ => ∅
  | .branch i j l r =>
      if χ i = χ j then insert s(i, j) (equalityEdges l χ)
      else equalityEdges r χ
