import AFTD.Prelude

/-!
# third_colour

Topic: combinatorics   Node: 9c43bd215145

Provenance: formalization of a published result. Source: arXiv:2612.08173 Section 2

The unique colour in Fin 3 different from two colours c₁ and c₂.
-/

/-- The unique third colour in Fin 3 distinct from two given colours. -/
def third_colour (c₁ c₂ : Fin 3) : Fin 3 := ⟨(6 - (c₁.1 + c₂.1)) % 3, by omega⟩
