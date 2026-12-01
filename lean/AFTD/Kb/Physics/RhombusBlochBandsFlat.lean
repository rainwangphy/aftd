import AFTD.Prelude
import AFTD.Kb.Physics.RhombusSecularMatrix

/-!
# rhombus_bloch_bands_flat

Topic: condensed_matter   Node: b2fb086a96e0

Provenance: formalization of a published result. Source: arXiv:2411.35842

For real parameters x and y, the property rhombus_bloch_bands_flat x y states that for all real numbers t and all complex numbers z_1 and z_2 with norm ‖z_1‖ = 1 and ‖z_2‖ = 1, the determinant of rhombus_secular_matrix x y t z_1 equals the determinant of rhombus_secular_matrix x y t z_2.
-/

/-- Predicate asserting that every Bloch decay band of the rhombus chain is flat (quasimomentum-independent). -/
def rhombus_bloch_bands_flat (x y : ℝ) : Prop :=
  ∀ (t : ℝ) (z₁ z₂ : ℂ), ‖z₁‖ = 1 → ‖z₂‖ = 1 →
    (rhombus_secular_matrix x y t z₁).det = (rhombus_secular_matrix x y t z₂).det
