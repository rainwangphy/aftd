import AFTD.Prelude
import AFTD.Kb.Tcs.SchurToroidalTwoCoordinateTest

/-!
# schur_phase_distinct_twists

Topic: quantum   Node: 9aee9eefae14

Provenance: helper lemma. Helper for OP-4043 on unique finite phase decompositions under tensor powers. Compare arXiv:2003.14405, Section 5.

Every finite list of slots admits unit complex twists such that the two ordered cross-products on each pair are distinct.
-/

set_option maxHeartbeats 1800000
open scoped ComplexConjugate

theorem schur_phase_distinct_twists (m : ℕ) :
    ∃ u : Fin m → ℂ, (∀ j, ‖u j‖=1) ∧
      ∀ i j, i ≠ j → u i * conj (u j) ≠ u j * conj (u i) := by
  let t (i : Fin m) : ℝ := (i.val : ℝ) + 2
  let u (i : Fin m) := ((t i:ℂ) + Complex.I) / ((t i:ℂ) - Complex.I)
  have minus (i) : (t i:ℂ) - Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    norm_num at this
  have plus (i) : (t i:ℂ) + Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    norm_num at this
  have un (i) : u i * conj (u i) = 1 := by
    simp only [u,map_div₀,map_add,map_sub,Complex.conj_ofReal,Complex.conj_I,sub_neg_eq_add,
      ← sub_eq_add_neg]
    field_simp [plus i,minus i]
  refine ⟨u,fun i => (SC2303.phase _).mpr (un i),?_⟩
  intro i j ne he
  have sq : u i ^ 2 = u j ^ 2 := by
    linear_combination u i * u j * he - (u i)^2 * un j + (u j)^2 * un i
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h
  · have d := (div_eq_div_iff (minus i) (minus j)).mp h
    have diff : (2*Complex.I) * ((t j:ℂ)-t i) = 0 := by linear_combination d
    have f := (mul_eq_zero.mp diff).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    have e : t j = t i := Complex.ofReal_injective (sub_eq_zero.mp f)
    apply ne
    apply Fin.ext
    simp [t] at e
    exact e.symm
  · unfold u at h
    rw [← neg_div] at h
    have d := (div_eq_div_iff (minus i) (minus j)).mp h
    have e : (t i:ℂ) * t j + 1 = 0 := by linear_combination d/2 + Complex.I_sq
    have f : t i * t j + 1 = 0 := by exact_mod_cast e
    have pos : 0 < t i * t j + 1 := by unfold t; positivity
    exact pos.ne' f
