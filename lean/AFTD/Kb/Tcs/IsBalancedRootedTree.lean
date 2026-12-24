import AFTD.Prelude
import AFTD.Kb.Tcs.RootedTreeDensity

/-!
# is_balanced_rooted_tree

Topic: combinatorics   Node: bea52ae82f09

Provenance: formalization of a published result. Source: scout/2612-34985-a-leaf-condition-for-the-bukh-conlon-conjecture.md:304

A rooted tree (T, R) is balanced if T is a tree, R is a nonempty proper subset of V(T) that is independent, and for every nonempty subset X of non-root vertices, e(T) - e(T - X) ≥ ρ |X|, where ρ is the density of (T, R).
-/

open Classical in
/-- A rooted tree (T, R) is balanced if R is an independent set and e(T) - e(T - X) ≥ ρ |X| for every non-empty X ⊆ V(T) \ R. -/
def is_balanced_rooted_tree {α : Type*} [Fintype α]
    (T : SimpleGraph α) (R : Finset α) : Prop := T.IsTree ∧ R.Nonempty ∧ R ⊂ Finset.univ ∧ T.IsIndepSet (R : Set α) ∧
  ∀ X ⊆ Finset.univ \ R, X.Nonempty →
    rooted_tree_density T R * (X.card : ℚ) ≤
      (T.edgeFinset.card : ℚ) - ((T.induce (↑(Finset.univ \ X) : Set α)).edgeFinset.card : ℚ)
