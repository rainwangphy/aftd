import AFTD.Prelude
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Tcs.G

/-!
# sinh_div_id_strictMonoOn

Topic: information   Node: 89eaba1020fd

Provenance: helper lemma. arXiv:2612.21934 Section II-B

The function $t \mapsto \frac{\sinh(2t)}{2t}$ is strictly increasing on $(0, \infty)$.
-/

lemma sinh_div_id_strictMonoOn_aux_g_pos {u : ℝ} (hu : 0 < u) :
    0 < u * Real.cosh u - Real.sinh u := by
  let g := fun x : ℝ => x * Real.cosh x - Real.sinh x
  have hg_cont : Continuous g :=
    (continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh
  have hg_deriv : ∀ x ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv g x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := hx
    have hd : HasDerivAt g (x * Real.sinh x) x := by
      have h1 : HasDerivAt (fun y => y * Real.cosh y) (1 * Real.cosh x + x * Real.sinh x) x :=
        hasDerivAt_id x |>.mul (Real.hasDerivAt_cosh x)
      have h2 : HasDerivAt Real.sinh (Real.cosh x) x := Real.hasDerivAt_sinh x
      have h3 := h1.sub h2
      have eq : 1 * Real.cosh x + x * Real.sinh x - Real.cosh x = x * Real.sinh x := by ring
      rwa [eq] at h3
    rw [hd.deriv]
    have h_sinh : 0 < Real.sinh x := by
      rw [Real.sinh_eq]
      have h1 : -x < x := by linarith [hx_pos]
      have h2 : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr h1
      linarith
    exact mul_pos hx_pos h_sinh
  have hg_mono : StrictMonoOn g (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hg_cont.continuousOn hg_deriv
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hu_mem : u ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (le_of_lt hu)
  have h_gt : g 0 < g u := hg_mono h0 hu_mem hu
  have hg0 : g 0 = 0 := by
    dsimp [g]
    simp
  rwa [hg0] at h_gt

/-- The function t ↦ sinh(2t)/(2t) is strictly increasing on (0, ∞). -/
theorem sinh_div_id_strictMonoOn :
    StrictMonoOn (fun t : ℝ => Real.sinh (2 * t) / (2 * t)) (Set.Ioi (0 : ℝ)) := by
  let f := fun t : ℝ => Real.sinh (2 * t) / (2 * t)
  have h_cont : ContinuousOn f (Set.Ioi (0 : ℝ)) := by
    apply ContinuousOn.div
    · exact (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousOn
    · exact (continuous_const.mul continuous_id).continuousOn
    · intro x hx
      have : 0 < x := hx
      linarith
  have h_deriv : ∀ t ∈ interior (Set.Ioi (0 : ℝ)), 0 < deriv f t := by
    intro t ht
    rw [isOpen_Ioi.interior_eq] at ht
    have ht_pos : 0 < t := ht
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have h_two_t_pos : 0 < 2 * t := by linarith
    have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
      have := (hasDerivAt_id t).const_mul 2
      simpa using this
    have h2 := (Real.hasDerivAt_sinh (2 * t)).comp t h1
    rw [mul_comm] at h2
    have h_ne : 2 * t ≠ 0 := mul_ne_zero two_ne_zero ht_ne
    have hd : HasDerivAt f
      ((2 * Real.cosh (2 * t) * (2 * t) - Real.sinh (2 * t) * 2) / (2 * t) ^ 2) t :=
      h2.div h1 h_ne
    rw [hd.deriv]
    have h_num : 0 < 2 * Real.cosh (2 * t) * (2 * t) - Real.sinh (2 * t) * 2 := by
      have h_alg : 2 * Real.cosh (2 * t) * (2 * t) - Real.sinh (2 * t) * 2 =
          2 * (2 * t * Real.cosh (2 * t) - Real.sinh (2 * t)) := by ring
      rw [h_alg]
      exact mul_pos two_pos (sinh_div_id_strictMonoOn_aux_g_pos h_two_t_pos)
    have h_den : 0 < (2 * t) ^ 2 := sq_pos_of_ne_zero h_ne
    exact div_pos h_num h_den
  exact strictMonoOn_of_deriv_pos (convex_Ioi 0) h_cont h_deriv
