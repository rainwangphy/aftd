import AFTD.Prelude

/-!
# core_augmented_graph

Topic: graphs   Node: 6978985a6caa

Provenance: helper lemma. step towards fixed_core_leaf_count_reconstruction

The augmented unit-edge tree of a core graph K on Fin v with attachment function a : Fin m → Fin v: take K on the left summand and attach one pendant vertex (Sum.inr i) to the core vertex Sum.inl (a i) for each leaf i, with no edges among pendants. (Written over an arbitrary K, not only a tree; for K a tree this is the unit-edge tree whose leaves are exactly the pendants and whose core is K.)
-/

/-- The unit-edge tree obtained from a core graph K by attaching pendant vertices at the vertices prescribed by a. -/
def core_augmented_graph {v m : ℕ} (K : SimpleGraph (Fin v)) (a : Fin m → Fin v) :
    SimpleGraph (Fin v ⊕ Fin m) := {
  Adj := fun p q => match p, q with
    | Sum.inl x, Sum.inl y => K.Adj x y
    | Sum.inl x, Sum.inr i => a i = x
    | Sum.inr i, Sum.inl x => a i = x
    | Sum.inr _, Sum.inr _ => False
  symm := Std.Symm.mk (fun p q h => by
    cases p with
    | inl x =>
      cases q with
      | inl y => exact K.symm.symm x y h
      | inr i => exact h
    | inr i =>
      cases q with
      | inl x => exact h
      | inr j => exact h)
  loopless := Std.Irrefl.mk (fun p h => by
    cases p with
    | inl x => exact K.loopless.irrefl x h
    | inr i => exact h) }
