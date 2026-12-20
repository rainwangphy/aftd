import AFTD.Prelude
import AFTD.Kb.Tcs.ComparisonTree
import AFTD.Kb.Tcs.ComparisonTreeEval

/-!
# comparison_tree_selects_mediocre

Topic: algorithms   Node: ac457414016a

Provenance: formalization of a published result. Source: scout/2612-27009-saving-comparisons-with-extra-keys-refuting-frances-yao-s-s.md:164

A comparison decision tree on n elements selects an (i, j)-mediocre element if for every permutation σ of Fin n, the element returned by evaluating the tree has at least j smaller elements and at least i larger elements.
-/

/-- A comparison decision tree selects an (i, j)-mediocre element if for every permutation, the returned key has at least j smaller and i larger elements. -/
def comparison_tree_selects_mediocre {n : ℕ} (T : ComparisonTree n) (i j : ℕ) : Prop := ∀ σ : Equiv.Perm (Fin n), j ≤ (σ (comparison_tree_eval (⇑σ) T)).val ∧
    (σ (comparison_tree_eval (⇑σ) T)).val + i < n
