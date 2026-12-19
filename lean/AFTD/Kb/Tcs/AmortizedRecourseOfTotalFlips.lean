import AFTD.Prelude

/-!
# amortized_recourse_of_total_flips

Topic: data_structures   Node: 525ff18b0748

Provenance: helper lemma. arXiv:2612.27990, Lemma 2

For natural numbers m, b, d, N, E, T, F with d > 0, T = 2E, 2E = dN, 0 < T, and (m - 1)(E - bN) ≤ F in ℝ, the amortized recourse satisfies F/T ≥ ((m - 1)/2)(1 - 2b/d).
-/

/-- Derivation of the amortized recourse lower bound F/T ≥ ((m-1)/2)(1 - 2b/d) from the total flip bound F ≥ (m-1)(|E| - bN) and 2|E| = dN. -/
lemma amortized_recourse_of_total_flips (m b d N E T F : ℕ) (hd : 0 < d)
    (hT : T = 2 * E) (hE : 2 * E = d * N)
    (hF : (m - 1 : ℝ) * ((E : ℝ) - (b : ℝ) * (N : ℝ)) ≤ (F : ℝ))
    (hT_pos : 0 < T) :
    ((m - 1 : ℝ) / 2) * (1 - 2 * (b : ℝ) / (d : ℝ)) ≤ (F : ℝ) / (T : ℝ) := by
  have hT_posR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_posR
  have hT_R : (T : ℝ) = 2 * (E : ℝ) := by norm_cast
  have hE_R : 2 * (E : ℝ) = (d : ℝ) * (N : ℝ) := by norm_cast
  have h_eq : ((m - 1 : ℝ) / 2) * (1 - 2 * (b : ℝ) / (d : ℝ)) * (T : ℝ) =
              (m - 1 : ℝ) * ((E : ℝ) - (b : ℝ) * (N : ℝ)) := by
    rw [hT_R]
    field_simp
    linear_combination - ((b : ℝ) * ((m : ℝ) - 1)) * hE_R
  rw [le_div_iff₀ hT_posR, h_eq]
  exact hF
