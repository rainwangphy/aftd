import AFTD.Prelude

/-!
# simple_graph_disjoint_union

Topic: combinatorial_games   Node: d79e0b751328

Provenance: helper lemma. step towards sum_color_cost_degenerate_sharp

The disjoint union of two simple graphs G on V and H on W, as a simple graph on the sum type V ⊕ W: vertices in different components are never adjacent.
-/

/-- Disjoint union of two simple graphs on the sum type. -/
def simple_graph_disjoint_union {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b => G.Adj a b
    | Sum.inr a, Sum.inr b => H.Adj a b
    | _, _ => False
  symm := ⟨by
    intro x y hxy
    cases x with
    | inl a =>
      cases y with
      | inl b => exact G.symm.symm a b hxy
      | inr b => exact hxy
    | inr a =>
      cases y with
      | inl b => exact hxy
      | inr b => exact H.symm.symm a b hxy⟩
  loopless := ⟨by
    intro x
    cases x with
    | inl a => exact G.loopless.irrefl a
    | inr a => exact H.loopless.irrefl a⟩
