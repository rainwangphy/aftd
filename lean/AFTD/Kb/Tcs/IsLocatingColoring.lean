import AFTD.Prelude
import AFTD.Kb.Tcs.DistToColor

/-!
# is_locating_coloring

Topic: graphs   Node: 3fbc418d4cfd

Provenance: formalization of a published result. Source: arXiv:2612.25442, Section 1

A proper coloring C of a graph G is locating if any two distinct vertices sharing the same color have different distance vectors to the color classes.
-/

/-- A proper coloring is locating if any two distinct vertices of the same color have different distance vectors to the color classes. -/
def is_locating_coloring {V α : Type*} (G : SimpleGraph V) (C : G.Coloring α) : Prop := ∀ ⦃u v : V⦄, C u = C v → (∀ c : α, dist_to_color G C u c = dist_to_color G C v c) → u = v
