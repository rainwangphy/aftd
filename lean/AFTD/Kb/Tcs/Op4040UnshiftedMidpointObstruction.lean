import AFTD.Prelude
import AFTD.Tactic.NumBounds
import AFTD.Kb.Tcs.Op3583RadialTerm
import AFTD.Kb.Tcs.Op3583RadialRec
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.Op4040ReflectedShiftObstruction

/-!
# op4040_unshifted_midpoint_obstruction

Topic: combinatorics   Node: 5b243419278e

Provenance: helper lemma. OP-4040, IN-2827. The unshifted midpoint in the discarded radial transport construction of IN-2547. For the unequal-radius extension of arXiv:2612.17520. Experiments 73122, 80091, 80111, 80122.

In dimension three at strength three, take T-coordinates 1 and 101/100 and find their midpoint M by averaging the inverse sixth powers. The proposed moments given by the products of the two radial factors of each mode divided by the square of the radial factor at M pair strictly negatively with the zonal coefficients of a nonnegative polynomial of degree three.
-/

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

theorem op4040_unshifted_midpoint_obstruction :
    let Y : ℝ := 101/100
    let M := (2/(1+(1/Y)^6))^(1/6 : ℝ)
    let G (k : ℕ) := op3583_radial_term 3 3 (3-k)
    ∃ f : ℕ → ℝ, (∀ t : ℝ, |t| ≤ 1 → 0 ≤ ∑ k ∈ range 4, f k * spherical_zonal_term 3 k t) ∧
      (∑ k ∈ range 4, f k * (G k 1 * G k Y / (G k M)^2)) < 0 := by
  let f : ℕ → ℝ := fun k =>
    if k=0 then 523/300 else if k=1 then -321/100 else if k=2 then 28/15 else -2/5
  refine ⟨f,?_,?_⟩
  · intro t ht
    obtain ⟨a,b,c⟩ := ZonalShift.firstThree 3 (by decide) t
    norm_num at a b c
    have h := mul_nonneg (sub_nonneg.mpr (abs_le.mp ht).2) (sq_nonneg (t-9/10))
    norm_num [sum_range_succ,f,(spherical_zonal_term_one 3 0 (by decide)).2]
    linarith only [h,a,b,c]
  · have recStep (k : ℕ) (b t : ℝ) : op3583_radial_rec (k+1) b t =
        ((b*t*(op3583_radial_rec k (b-2) t).1 - (t^2-1)*(op3583_radial_rec k (b-2) t).2) / (b-k),
          ((k:ℝ)+1)*(op3583_radial_rec k (b-2) t).1) := rfl
    have recZero (b t : ℝ) : op3583_radial_rec 0 b t = (1,0) := rfl
    norm_num [sum_range_succ,f,op3583_radial_term,recStep,recZero]
    num_ineq
