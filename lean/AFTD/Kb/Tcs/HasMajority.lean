import AFTD.Prelude
import AFTD.Kb.Tcs.IsMajorityBall

/-!
# hasMajority

Topic: algorithms   Node: 34efe384e2dd

Provenance: formalization of a published result. Source: arXiv:2612.09448, Section 1

A coloring chi on n elements has a strict majority color if some ball v has a strict majority color.
-/

/-- Predicate that a coloring has a strict majority color. -/
def hasMajority {n : ℕ} {C : Type*} [DecidableEq C] (χ : Fin n → C) : Prop := ∃ v : Fin n, isMajorityBall χ v
