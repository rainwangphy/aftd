import AFTD.Prelude
import AFTD.Kb.Tcs.FourierSparsity
import AFTD.Kb.Tcs.BooleanAnalysisChiS
import AFTD.Kb.Tcs.BooleanAnalysisBoolCube
import AFTD.Kb.Tcs.BooleanAnalysisExpect
import AFTD.Kb.Tcs.BooleanAnalysisFourierCoeff
import AFTD.Kb.Tcs.BooleanAnalysisWalshExpansion
import AFTD.Kb.Tcs.BooleanAnalysisInnerProduct
import AFTD.Kb.Tcs.BooleanAnalysisUniformWeight

/-!
# fourier_sparsity_eq_zero_iff

Topic: circuits   Node: eb411a21db22

Provenance: helper lemma. arXiv:2611.32163 Theorem 14

A real-valued Boolean function f : (Fin n → Bool) → ℝ has Fourier sparsity 0 if and only if f is identically zero.
-/

/-- A real-valued Boolean function has Fourier sparsity zero if and only if it is identically zero. -/
theorem fourier_sparsity_eq_zero_iff {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    fourierSparsity f = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext x
    have h_coeff : ∀ S : Finset (Fin n), BooleanAnalysis.fourierCoeff f S = 0 := by
      intro S
      by_contra hc
      have hS : S ∈ Finset.filter (fun S : Finset (Fin n) => BooleanAnalysis.fourierCoeff f S ≠ 0) Finset.univ := by
        simp [hc]
      have h_card_pos : 0 < Finset.card (Finset.filter (fun S : Finset (Fin n) => BooleanAnalysis.fourierCoeff f S ≠ 0) Finset.univ) := by
        exact Finset.card_pos.mpr ⟨S, hS⟩
      unfold fourierSparsity at h
      omega
    have hw := BooleanAnalysis.walsh_expansion f x
    rw [hw]
    simp [h_coeff]
  · rintro rfl
    unfold fourierSparsity
    have h0 : (Finset.filter (fun S : Finset (Fin n) => BooleanAnalysis.fourierCoeff (0 : (Fin n → Bool) → ℝ) S ≠ 0) Finset.univ) = ∅ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold BooleanAnalysis.fourierCoeff BooleanAnalysis.innerProduct BooleanAnalysis.expect
      simp
    rw [h0]
    exact Finset.card_empty
