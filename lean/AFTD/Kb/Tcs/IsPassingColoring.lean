import AFTD.Prelude
import AFTD.Kb.Tcs.ComparisonGraph
import AFTD.Kb.Tcs.ComparisonOutcome

/-!
# is_passing_coloring

Topic: np_completeness   Node: f3bb0554f2e8

Provenance: formalization of a published result. Source: scout/2612-29353-programmable-polynomial-graphs-np-completeness-of-andreev-s.md:520

A 3-coloring c : G.V → Fin 3 of a comparison graph G is passing if c G.anchor_u = 0, c G.anchor_v = 1, and for every edge e : G.E, the comparison outcome (ComparisonOutcome.equal if c (G.src e) = c (G.tgt e) else ComparisonOutcome.different) belongs to G.allowed e.
-/

/-- A 3-coloring of a comparison graph is passing if it assigns colors 0 and 1 to the anchor vertices and satisfies the allowed outcome on every edge. -/
def is_passing_coloring (G : ComparisonGraph) (c : G.V → Fin 3) : Prop := c G.anchor_u = 0 ∧
  c G.anchor_v = 1 ∧
  ∀ e : G.E,
    (if c (G.src e) = c (G.tgt e) then ComparisonOutcome.equal else ComparisonOutcome.different) ∈ G.allowed e
