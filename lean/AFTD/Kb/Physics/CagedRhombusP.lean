import AFTD.Prelude
import AFTD.Kb.Physics.So3RotU
import AFTD.Kb.Physics.So3RotV

/-!
# caged_rhombus_p

Topic: condensed_matter   Node: e7f5d00fcee1

Provenance: helper lemma. helper definition for OP-3188 (random caged spin rhombi; proposed here from the uniform caging family of arXiv:2411.35842)

For a sign b : Bool (true = +1, false = -1), caged_rhombus_p b is the 3×3 real rotation matrix P_b = U_b V_b, where U_b = so3_rot_u x y and V_b = so3_rot_v x y with x = (if b then 1 else -1) * (2π/3) / √3 and y = (2π/3) * √(2/3); that is, U_b and V_b are the rotations by angle 2π/3 about the unit vectors u_b = (√(2/3), b/√3, 0) and v_b = (-√(2/3), b/√3, 0).
-/

noncomputable def caged_rhombus_p (b : Bool) : Matrix (Fin 3) (Fin 3) ℝ :=
  so3_rot_u ((if b then 1 else -1) * (2 * Real.pi / 3) / Real.sqrt 3) ((2 * Real.pi / 3) * Real.sqrt (2 / 3)) *
    so3_rot_v ((if b then 1 else -1) * (2 * Real.pi / 3) / Real.sqrt 3) ((2 * Real.pi / 3) * Real.sqrt (2 / 3))
