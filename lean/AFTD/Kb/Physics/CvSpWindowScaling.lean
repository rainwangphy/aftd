import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.CvEval
import AFTD.Kb.Physics.CvSpInverseWindowInput

/-!
# cv_sp_window_scaling

Topic: quantum_mechanics   Node: c21a308f5135

Provenance: original. Related work: He, Hou, Shu and Zhao, arXiv:2612.01750v1, Theorem 4.27, Corollary 4.28 and Example 4.29; AFTD OP-3057.

For a finite binary series-parallel CV tree H and reals r,L,R this predicate means that r is an interior fixed point of cv_eval H, 1<L≤R, the derivatives within the closed left and right half-lines at r exist with values L and R respectively, and for every y in (0,1) different from r there is a finite real C>0 such that the absolute distance of cv_sp_inverse_window_input H n y from r multiplied by L^n when y<r and R^n otherwise tends to C as the natural generation n tends to infinity.
-/

def cv_sp_window_scaling (H : SeriesParallelTree) (r L R : ℝ) : Prop := r ∈ Set.Ioo 0 1 ∧ cv_eval H r = r ∧ 1 < L ∧ L ≤ R ∧
  HasDerivWithinAt (cv_eval H) L (Set.Iic r) r ∧
  HasDerivWithinAt (cv_eval H) R (Set.Ici r) r ∧
  ∀ y ∈ Set.Ioo (0 : ℝ) 1, y ≠ r → ∃ C : ℝ, 0 < C ∧
    Filter.Tendsto (fun n : ℕ => (if y < r then L else R)^n *
      |cv_sp_inverse_window_input H n y - r|) Filter.atTop (nhds C)
