import AFTD.Prelude
import AFTD.Kb.Tcs.TreeAttachPendantPath

/-!
# tree_attach_pendant_paths_swap_iso

Topic: graphs   Node: 2305ac21dca8

Provenance: helper lemma. Pendant-arm reindexing for OP-2435, arXiv:2611.34295.

The graph isomorphism that swaps two pendant paths attached to the same root and fixes all original core vertices.
-/

def tree_attach_pendant_paths_swap_iso {V : Type*} (a b : ℕ) (G : SimpleGraph V) (r : V) :
    tree_attach_pendant_path a (tree_attach_pendant_path b G r) (.inr r) ≃g
    tree_attach_pendant_path b (tree_attach_pendant_path a G r) (.inr r) where
  toEquiv := {
    toFun := fun | .inl x => .inr (.inl x) | .inr (.inl y) => .inl y | .inr (.inr v) => .inr (.inr v)
    invFun := fun | .inl y => .inr (.inl y) | .inr (.inl x) => .inl x | .inr (.inr v) => .inr (.inr v)
    left_inv := by rintro (x | (y | v)) <;> rfl
    right_inv := by rintro (y | (x | v)) <;> rfl }
  map_rel_iff' := by
    rintro (x | (y | v)) (x' | (y' | v')) <;> simp [tree_attach_pendant_path]
