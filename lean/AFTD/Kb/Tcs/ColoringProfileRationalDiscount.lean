import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Tcs.F

/-!
# coloring_profile_rational_discount

Topic: information   Node: 6818251112da

Provenance: helper lemma. Scalar certificate for coloring_profile_shared_budget toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

For real x put v=max(x,0) and let φ(x)=(1−exp(−x))/x for x>0 and 1 otherwise. Then φ(x)≤(30240+840v²+2v⁴)/(30240+15120v+3360v²+420v³+30v⁴+v⁵).
-/

namespace ColoringRational

noncomputable def P (x : ℝ) :=
  30240+15120*x+3360*x^2+420*x^3+30*x^4+x^5

noncomputable def Q (x : ℝ) :=
  15120+6720*x+1260*x^2+120*x^3+5*x^4

noncomputable def upper (x : ℝ) :=
  let v := max x 0
  (30240+840*v^2+2*v^4) / P v

lemma pp {x : ℝ} (hx : 0 ≤ x) : 0 < P x := by
  unfold P
  positivity

lemma deriv (x : ℝ) : HasDerivAt P (Q x) x := by
  have hi := hasDerivAt_id' x
  have hh := (((((hasDerivAt_const x (30240 : ℝ)).add (hi.const_mul 15120)).add
    ((hi.pow 2).const_mul 3360)).add ((hi.pow 3).const_mul 420)).add
    ((hi.pow 4).const_mul 30)).add (hi.pow 5)
  unfold P Q
  convert! hh using 1
  norm_num
  ring

lemma ratio {x : ℝ} (hx : 0 ≤ x) :
    P (-x)/P x ≤ Real.exp (-x) := by
  let F (y : ℝ) := Real.exp y * P (-y) / P y
  have hd (y : ℝ) (hy : 0 ≤ y) : HasDerivAt F (Real.exp y * (-(y^10)) / (P y)^2) y := by
    have h1 := (deriv (-y)).comp y (hasDerivAt_id' y).neg
    have hh := ((Real.hasDerivAt_exp y).mul h1).div (deriv y) (pp hy).ne'
    convert! hh using 1
    simp only [Pi.mul_apply,Function.comp_apply]
    unfold Q P
    ring
  have hdiff : DifferentiableOn ℝ F (Set.Ici 0) := fun y hy =>
    (hd y hy).differentiableAt.differentiableWithinAt
  have ha : AntitoneOn F (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) hdiff.continuousOn
      (hdiff.mono interior_subset) ?_
    intro y hy
    rw [(hd y (interior_subset hy)).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos y).le (neg_nonpos.mpr (by positivity)))
      (sq_nonneg _)
  have h := ha (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  have he : F 0 = 1 := by norm_num [F,P]
  rw [he] at h
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos x),mul_comm,← mul_div_assoc]
  exact h

end ColoringRational

theorem coloring_profile_rational_discount (x : ℝ) :
    ColoringHarmonic.phi x ≤ ColoringRational.upper x := by
  rcases le_or_gt x 0 with hx|hx
  · norm_num [ColoringHarmonic.phi,ColoringRational.upper,ColoringRational.P,hx,max_eq_right hx]
  have hp := ColoringRational.pp hx.le
  have hh := ColoringRational.ratio hx.le
  rw [ColoringHarmonic.phi,if_neg hx.not_ge,ColoringRational.upper,max_eq_left hx.le]
  refine le_trans (div_le_div_of_nonneg_right (sub_le_sub_left hh 1) hx.le) ?_
  apply le_of_eq
  field_simp
  unfold ColoringRational.P
  ring
