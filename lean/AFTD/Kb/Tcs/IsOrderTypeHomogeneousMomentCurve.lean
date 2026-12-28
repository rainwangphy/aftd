import AFTD.Prelude
import AFTD.Kb.Tcs.MomentCurve
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# is_order_type_homogeneous_moment_curve

Topic: combinatorics   Node: 221163199930

Provenance: helper lemma. step towards alternating_tverberg_tolerance_r_two

The moment curve configuration (k, k², …, k^d) on Fin n is order-type homogeneous, with all (d+1)-point determinants positive.
-/

set_option maxHeartbeats 1200000

/-- The moment curve configuration on Fin n is order-type homogeneous (all orientations positive). -/
theorem is_order_type_homogeneous_moment_curve (d n : ℕ) :
    is_order_type_homogeneous d n (moment_curve d n) := by
  left
  intro f
  let v : Fin (d+1) → ℝ := fun j => ((f j).val : ℝ)
  have hmat : (fun i j => Matrix.vecCons (1 : ℝ) (moment_curve d n (f j)) i) =
      (Matrix.vandermonde v).transpose := by
    ext i j
    cases i using Fin.cases with
    | zero => simp [Matrix.vandermonde_apply]
    | succ i => simp [Matrix.vandermonde_apply, moment_curve, v]
  rw [hmat, Matrix.det_transpose, Matrix.det_vandermonde]
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => sub_pos.mpr ?_
  have hlt : (f i).val < (f j).val := f.strictMono (Finset.mem_Ioi.mp hj)
  dsimp [v]
  exact_mod_cast hlt
