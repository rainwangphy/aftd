import AFTD.Prelude
import AFTD.Kb.Tcs.ThirdColour

/-!
# third_colour_ne

Topic: combinatorics   Node: 6308083ca4f9

Provenance: helper lemma. arXiv:2612.08173 Section 2

The third colour of two distinct colours c₁ ≠ c₂ is distinct from both c₁ and c₂.
-/

/-- If c₁ ≠ c₂, then third_colour c₁ c₂ is distinct from both c₁ and c₂. -/
theorem third_colour_ne (c₁ c₂ : Fin 3) (h : c₁ ≠ c₂) :
    third_colour c₁ c₂ ≠ c₁ ∧ third_colour c₁ c₂ ≠ c₂ := by
  constructor <;> intro heq
  · have hv : (6 - (c₁.1 + c₂.1)) % 3 = c₁.1 := by
      simpa [third_colour] using congrArg Fin.val heq
    have h1 := c₁.isLt
    have h2 := c₂.isLt
    omega
  · have hv : (6 - (c₁.1 + c₂.1)) % 3 = c₂.1 := by
      simpa [third_colour] using congrArg Fin.val heq
    have h1 := c₁.isLt
    have h2 := c₂.isLt
    omega
