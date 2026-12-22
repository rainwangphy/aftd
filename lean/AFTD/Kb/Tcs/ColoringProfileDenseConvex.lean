import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge
import AFTD.Kb.Tcs.ColoringProfileDisjointMass
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal

/-!
# coloring_profile_dense_convex

Topic: information   Node: 8ab0697a2579

Provenance: helper lemma. Two affine bounds for the continuous factor limit in OP-3937, arXiv:2612.27023, Conjecture VII.14.

The truncated discount function is convex on the nonnegative half-line.
-/

set_option maxHeartbeats 2000000

theorem coloring_profile_dense_convex : ConvexOn ℝ (Set.Ici 0) ColoringHarmonic.phi := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  let z := a*x+b*y
  have he (u : ℝ) (hu : 0 ≤ u) : ColoringHarmonic.phi u = ColoringMass.phi u 1 := by
    rcases hu.eq_or_lt with rfl|ht
    · simp [ColoringHarmonic.phi, ColoringMass.phi]
    simp [ColoringHarmonic.phi,ColoringMass.phi,ht.not_ge,ht.ne']
  let f := fun s => a*ColoringMass.phi x s+b*ColoringMass.phi y s-ColoringMass.phi z s
  have hd (s : ℝ) : HasDerivAt f
      (a*Real.exp (-x*s)+b*Real.exp (-y*s)-Real.exp (-z*s)) s :=
    (((ColoringMass.dphi x s).const_mul a).add ((ColoringMass.dphi y s).const_mul b)).sub
      (ColoringMass.dphi z s)
  have hmono : Monotone f := by
    apply monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt)
    intro s
    rw [(hd s).deriv,sub_nonneg]
    have h := convexOn_exp.2 (Set.mem_univ (-x*s)) (Set.mem_univ (-y*s)) ha hb hab
    simp only [smul_eq_mul] at h
    rwa [show -z*s=a*(-x*s)+b*(-y*s) by unfold z; ring]
  have h0 (u : ℝ) : ColoringMass.phi u 0 = 0 := by simp [ColoringMass.phi]
  have h := hmono zero_le_one
  simp only [f,h0,mul_zero,zero_add,sub_zero,sub_nonneg] at h
  simp only [smul_eq_mul]
  rw [he x hx',he y hy',he z (by unfold z; positivity)]
  exact h
