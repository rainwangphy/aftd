import AFTD.Prelude

/-!
# coloring_profile_chord_monotone

Topic: information   Node: 4c752bf02f3d

Provenance: helper lemma. Eliminating total residual activity from the sufficient price test for coloring_profile_shared_budget, toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

For natural t, positive s, 0 < u ≤ v and M ≥ 0 the exponential of t log s plus M times the log secant slope from s to s+v is at most its value for endpoint s+u.
-/

theorem coloring_profile_chord_monotone {s u v M : ℝ} (t : ℕ)
    (hs : 0 < s) (hu : 0 < u) (huv : u ≤ v) (hM : 0 ≤ M) :
    Real.exp ((t : ℝ)*Real.log s + M*((Real.log (s+v)-Real.log s)/v)) ≤
      Real.exp ((t : ℝ)*Real.log s + M*((Real.log (s+u)-Real.log s)/u)) := by
  have hv := hu.trans_le huv
  have ha : 0 ≤ 1-u/v := sub_nonneg.mpr ((div_le_one hv).mpr huv)
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr hs)
      (Set.mem_Ioi.mpr (add_pos hs hv)) ha (div_nonneg hu.le hv.le) (by ring)
  simp only [smul_eq_mul] at h
  rw [show (1-u/v)*s+u/v*(s+v) = s+u by field_simp; ring] at h
  apply Real.exp_le_exp.mpr
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hM
  field_simp at h ⊢
  linarith only [h]
