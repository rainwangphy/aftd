import AFTD.Prelude
import AFTD.Kb.Tcs.EmbedC
import AFTD.Kb.Tcs.BellProj

/-!
# embed_c_bell_proj_zero

Topic: quantum   Node: 241282314be0

Provenance: helper lemma. arXiv:2612.48981 Lemma 2 proof

For any natural number d and any complex d × d matrix E, if embed_c d E * bell_proj d = 0, then E = 0.
-/

/-- If embed_c d E * bell_proj d = 0, then E = 0. -/
theorem embed_c_bell_proj_zero (d : ℕ) (E : Matrix (Fin d) (Fin d) ℂ)
    (h : embed_c d E * bell_proj d = 0) : E = 0 := by
  ext i j
  have h_entry := congr_fun (congr_fun h (j, i)) (j, j)
  rw [Matrix.mul_apply] at h_entry
  dsimp [embed_c, bell_proj] at h_entry
  have h_sum : (∑ j_1 : Fin d × Fin d,
      (if j = j_1.1 then (1 : ℂ) else 0) * E i j_1.2 * if j_1.1 = j_1.2 ∧ j = j then (1 : ℂ) / d else 0) =
      (if j = j then (1 : ℂ) else 0) * E i j * if j = j ∧ j = j then (1 : ℂ) / d else 0 := by
    apply Finset.sum_eq_single (j, j)
    · intro ⟨a, c⟩ _ h_ne
      by_cases ha : j = a
      · subst ha
        have hc : j ≠ c := fun h_eq => h_ne (Prod.ext rfl h_eq.symm)
        simp [hc]
      · simp [ha]
    · intro hj
      exact False.elim (hj (Finset.mem_univ _))
  rw [h_sum] at h_entry
  simp only [if_true, and_self, one_mul] at h_entry
  have hd : (d : ℂ) ≠ 0 := by
    have : d ≠ 0 := by
      rintro rfl
      exact j.elim0
    exact Nat.cast_ne_zero.mpr this
  have h_div : (1 : ℂ) / d ≠ 0 := one_div_ne_zero hd
  exact mul_eq_zero.mp h_entry |>.resolve_right h_div
