import AFTD.Prelude

/-!
# isMajorityBall

Topic: algorithms   Node: 627b8d16866a

Provenance: formalization of a published result. Source: arXiv:2612.09448, Section 1

A ball v in an n-element coloring chi has a strict majority color if strictly more than half of all balls share its color.
-/

/-- Predicate that a ball v has a strict majority color under coloring chi. -/
def isMajorityBall {n : ℕ} {C : Type*} [DecidableEq C] (χ : Fin n → C) (v : Fin n) : Prop := n < 2 * (Finset.univ.filter (fun u => χ u = χ v)).card
