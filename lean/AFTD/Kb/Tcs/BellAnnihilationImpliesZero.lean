import AFTD.Prelude
import AFTD.Kb.Tcs.BellVector
import AFTD.Kb.Tcs.EmbedInput

/-!
# bell_annihilation_implies_zero

Topic: quantum   Node: fb7bac073410

Provenance: helper lemma. arXiv:2612.48981, Lemma 2 proof

For dimension d ≥ 2 and any complex matrix E on Fin d, if (embed_input E).mulVec (bell_vector d) = 0, then E = 0.
-/

/-- If (I ⊗ E)|Φ_d⟩ = 0 for an operator on C, then E = 0. -/
theorem bell_annihilation_implies_zero {d : ℕ} (hd : 2 ≤ d)
    (E : Matrix (Fin d) (Fin d) ℂ)
    (h : (embed_input E).mulVec (bell_vector d) = 0) :
    E = 0 := by
  ext c a1
  have h1 := congr_fun h (a1, c)
  rw [Matrix.mulVec_apply_eq_sum, Fintype.sum_prod_type] at h1
  simp only [embed_input, bell_vector] at h1
  simp at h1
  rcases h1 with hE | rfl
  · exact hE
  · omega
