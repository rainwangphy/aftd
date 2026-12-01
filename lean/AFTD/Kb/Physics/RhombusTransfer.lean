import AFTD.Prelude
import AFTD.Kb.Physics.So3RotU
import AFTD.Kb.Physics.So3RotV

/-!
# rhombus_transfer

Topic: condensed_matter   Node: 923043f1e830

Provenance: formalization of a published result. Source: arXiv:2411.35842

The single-cell spin transfer matrix for the rhombus cell, defined as the sum UV + VU of the composite rotations along the two arms.
-/

/-- The single-cell two-arm spin transfer matrix UV + VU for a rhombus cell. -/
noncomputable def rhombus_transfer (x y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  so3_rot_u x y * so3_rot_v x y + so3_rot_v x y * so3_rot_u x y
