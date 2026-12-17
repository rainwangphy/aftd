import AFTD.Prelude
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.LuTernaryMultiplier

/-!
# lu_rotation_row_transfer

Topic: graphs   Node: 8bef4b4fc7af

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. The two-line criterion in In2157/Notes.md, experiments 65212 and 65221.

Matrix identity for the two-line criterion over an arbitrary field. Write the spectral variable as X, before substituting a square. A pair of Jacobi weights b,a acts on the rows of the gauge after removing the extra factor from the first row. The resulting rows in the formula intertwine the turn matrix with determinant c=2−t². Expand the four entries with Matrix.mul_apply and Fin.sum_univ_two, push polynomial constants inside sums and products, then ring.
-/

open Polynomial LUCurve in
theorem lu_rotation_row_transfer {F : Type} [Field F] (U V W S : F[X]) (t a b : F) :
    let c := (2 : F) - t^2
    let P := X*U-W
    let Q := V-C t*U
    let E := X*Q-S+C t*W
    let R := E-C b*Q
    C c • ((!![X-C b, -C a; X, -C a] : Matrix (Fin 2) (Fin 2) F[X]) *
      !![C a*U,C a*V; W,S]) =
    C a • ((!![-R,C c*(P-C b*U)+(X-C t)*R; -E,C c*P+(X-C t)*E] :
      Matrix (Fin 2) (Fin 2) F[X]) * !![X-C t,C t*X-2;1,C t]) := by
  intro c P Q E R
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> {
    simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue]
    dsimp [R, E, Q, P, c]
    simp only [map_sub, map_pow, map_ofNat]
    ring
  }
