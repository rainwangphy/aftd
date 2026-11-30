import AFTD.Prelude
import AFTD.Kb.Tcs.BoundingBoxContains
import AFTD.Kb.Tcs.GuillotineTreeRectangles
import AFTD.Kb.Tcs.GuillotineTree
import AFTD.Kb.Tcs.GuillotineTreeVertices
import AFTD.Kb.Tcs.BoundingBox

/-!
# guillotine_min_guards

Topic: algorithms   Node: 5963edba386b

Provenance: formalization of a published result. Source: arXiv:2611.36704 Definition 2 (RVG), Complete Rectangulations are no Easier to Guard

Function guillotine_min_guards (b : BoundingBox α) (t : GuillotineTree α) : ℕ defined as sInf {k : ℕ | ∃ g : Finset (α × α), g.card = k ∧ g ⊆ guillotine_tree_vertices b t ∧ ∀ r ∈ guillotine_tree_rectangles b t, ∃ v ∈ g, bounding_box_contains r v}.
-/

/-- The minimum cardinality of a vertex-guard set covering all rectangles. -/
noncomputable def guillotine_min_guards {α : Type*} [LinearOrder α] [DecidableEq α] (b : BoundingBox α) (t : GuillotineTree α) : ℕ :=
  sInf {k : ℕ | ∃ g : Finset (α × α), g.card = k ∧
    g ⊆ guillotine_tree_vertices b t ∧
    ∀ r ∈ guillotine_tree_rectangles b t, ∃ v ∈ g, bounding_box_contains r v}
