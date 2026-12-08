import AFTD.Prelude
import AFTD.Kb.Physics.CagedRhombusP
import AFTD.Kb.Physics.CagedRhombusQ

/-!
# caged_rhombus_transfer

Topic: condensed_matter   Node: d16fef275d71

Provenance: helper lemma. step towards random_caged_spin_rhombi_lifshitz_heat_tail

The single-cell spin transfer matrix T_b = P_b + Q_b for the rhombus cell with sign b.
-/

/-- The single-cell spin transfer matrix T_b = P_b + Q_b for the rhombus cell with sign b. -/
noncomputable def caged_rhombus_transfer (b : Bool) : Matrix (Fin 3) (Fin 3) ℝ := caged_rhombus_p b + caged_rhombus_q b
