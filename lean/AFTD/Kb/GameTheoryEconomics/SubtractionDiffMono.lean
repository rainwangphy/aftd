import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubtractionDiff

/-!
# subtraction_diff_mono

Topic: combinatorial_games   Node: 3acc5870a7dc

Provenance: helper lemma. arXiv:2612.03786 Section 2

For any natural number n and subsets U₁, U₂, V₁, and V₂ of Fin n → ℕ, if U₁ ⊆ U₂ and V₁ ⊆ V₂, then subtraction_diff U₁ V₁ is a subset of subtraction_diff U₂ V₂.
-/

/-- Monotonicity of subtraction_diff in both arguments under set inclusion. -/
theorem subtraction_diff_mono {n : ℕ} {U₁ U₂ V₁ V₂ : Set (Fin n → ℕ)}
    (hU : U₁ ⊆ U₂) (hV : V₁ ⊆ V₂) :
    subtraction_diff U₁ V₁ ⊆ subtraction_diff U₂ V₂ := by
  intro x hx
  dsimp [subtraction_diff] at hx ⊢
  rcases hx with ⟨u, hu, v, hv, heq⟩
  exact ⟨u, hU hu, v, hV hv, heq⟩
