import AFTD.Prelude

/-!
# is_recoloring_step

Topic: graphs   Node: 33bb8b001523

Provenance: formalization of a published result. Source: arXiv:2612.08268, Section 1

Two colorings differ by a single recoloring step if there is a unique vertex at which they differ.
-/

/-- A recoloring step between two colorings changes the color of exactly one vertex. -/
def is_recoloring_step {V C : Type*} [DecidableEq V] [DecidableEq C] (c₁ c₂ : V → C) : Prop := ∃! u : V, c₁ u ≠ c₂ u
