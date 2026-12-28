import AFTD.Prelude
import AFTD.Kb.Tcs.AvoidsPattern

/-!
# injective_word_complex_is_pure

Topic: combinatorics   Node: a6d52b455229

Provenance: formalization of a published result. Source: arXiv:2612.40442 Section 1

The complex of σ-avoiding injective words over {1, ..., n} is pure if all its maximal faces have the same length.
-/

/-- Purity of the complex of σ-avoiding injective words. -/
def injective_word_complex_is_pure (n : ℕ) (σ : List ℕ) : Prop :=
  ∀ w₁ w₂ : List ℕ,
    ((w₁.Nodup ∧ w₁.all (fun x => 1 ≤ x && x ≤ n) = true ∧ avoids_pattern σ w₁ = true) ∧
      ∀ w' : List ℕ, (w'.Nodup ∧ w'.all (fun x => 1 ≤ x && x ≤ n) = true ∧ avoids_pattern σ w' = true) → w₁.Sublist w' → w' = w₁) →
    ((w₂.Nodup ∧ w₂.all (fun x => 1 ≤ x && x ≤ n) = true ∧ avoids_pattern σ w₂ = true) ∧
      ∀ w' : List ℕ, (w'.Nodup ∧ w'.all (fun x => 1 ≤ x && x ≤ n) = true ∧ avoids_pattern σ w' = true) → w₂.Sublist w' → w' = w₂) →
    w₁.length = w₂.length
