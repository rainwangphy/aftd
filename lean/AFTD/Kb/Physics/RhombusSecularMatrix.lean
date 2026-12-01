import AFTD.Prelude
import AFTD.Kb.Physics.RhombusTransfer

/-!
# rhombus_secular_matrix

Topic: condensed_matter   Node: a5c654c90b43

Provenance: formalization of a published result. Source: arXiv:2411.35842

For real numbers x, y, t and a complex number z, the reduced secular matrix rhombus_secular_matrix x y t z is the 3x3 complex matrix (t : ℂ) • 1 - (z • S + z⁻¹ • S.transpose), where S is rhombus_transfer x y mapped entrywise to ℂ by Complex.ofReal.
-/

/-- Reduced secular matrix t I - (z S + z⁻¹ Sᵀ) for the rhombus chain with real secular parameter t and quasimomentum phase z. -/
noncomputable def rhombus_secular_matrix (x y t : ℝ) (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let S : Matrix (Fin 3) (Fin 3) ℂ := (rhombus_transfer x y).map Complex.ofReal
  (t : ℂ) • 1 - (z • S + z⁻¹ • S.transpose)
