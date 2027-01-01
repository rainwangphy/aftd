import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# edges_nest

Topic: graphs   Node: 9dbe869399c9

Provenance: formalization of a published result. Source: arXiv:2612.47359 Section 1

Two edges in a linearly ordered vertex set nest if one is strictly contained inside the other.
-/

/-- Two edges (u₁, v₁) and (u₂, v₂) with u₁ < v₁ and u₂ < v₂ nest if one is strictly contained inside the other. -/
def edges_nest {V : Type*} [LinearOrder V] (u₁ v₁ u₂ v₂ : V) : Prop := (u₁ < u₂ ∧ v₂ < v₁) ∨ (u₂ < u₁ ∧ v₁ < v₂)
