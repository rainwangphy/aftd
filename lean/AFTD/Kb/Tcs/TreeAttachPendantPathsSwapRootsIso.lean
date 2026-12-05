import AFTD.Prelude
import AFTD.Kb.Tcs.TreeAttachPendantPath

/-!
# tree_attach_pendant_paths_swap_roots_iso

Topic: graphs   Node: eac165dd3775

Provenance: helper lemma. Order of pendant path attachments in OP-2435, arXiv:2611.34295.

Swapping two paths attached to arbitrary specified core vertices induces a graph isomorphism fixing each core vertex.
-/

def tree_attach_pendant_paths_swap_roots_iso {V : Type*} (a b : ℕ) (G : SimpleGraph V) (r s : V) :
    tree_attach_pendant_path a (tree_attach_pendant_path b G s) (.inr r) ≃g
    tree_attach_pendant_path b (tree_attach_pendant_path a G r) (.inr s) where
  toEquiv := {
    toFun := fun | .inl x => .inr (.inl x) | .inr (.inl y) => .inl y | .inr (.inr v) => .inr (.inr v)
    invFun := fun | .inl y => .inr (.inl y) | .inr (.inl x) => .inl x | .inr (.inr v) => .inr (.inr v)
    left_inv := by rintro (x | (y | v)) <;> rfl
    right_inv := by rintro (y | (x | v)) <;> rfl }
  map_rel_iff' := by
    rintro (x | (y | v)) (x' | (y' | v')) <;> first | rfl | simp only [Equiv.coe_fn_mk, tree_attach_pendant_path, Sum.inr.injEq, reduceCtorEq, and_false]
