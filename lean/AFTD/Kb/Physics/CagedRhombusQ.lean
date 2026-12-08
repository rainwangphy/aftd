import AFTD.Prelude
import AFTD.Kb.Physics.So3RotU
import AFTD.Kb.Physics.So3RotV

/-!
# caged_rhombus_q

Topic: condensed_matter   Node: a4a32a00a48f

Provenance: helper lemma. helper definition for OP-3188 (random caged spin rhombi; proposed here from the uniform caging family of arXiv:2411.35842)

For a sign b : Bool (true = +1, false = -1), caged_rhombus_q b is the 3×3 real rotation matrix Q_b = V_b U_b, with U_b = so3_rot_u x y and V_b = so3_rot_v x y for x = (if b then 1 else -1) * (2π/3) / √3 and y = (2π/3) * √(2/3), the same rotations as in caged_rhombus_p in the opposite order.
-/

noncomputable def caged_rhombus_q (b : Bool) : Matrix (Fin 3) (Fin 3) ℝ :=
  so3_rot_v ((if b then 1 else -1) * (2 * Real.pi / 3) / Real.sqrt 3) ((2 * Real.pi / 3) * Real.sqrt (2 / 3)) *
    so3_rot_u ((if b then 1 else -1) * (2 * Real.pi / 3) / Real.sqrt 3) ((2 * Real.pi / 3) * Real.sqrt (2 / 3))
