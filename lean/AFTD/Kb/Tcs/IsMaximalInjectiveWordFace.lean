import AFTD.Prelude
import AFTD.Kb.Tcs.AvoidsPattern

/-!
# is_maximal_injective_word_face

Topic: combinatorics   Node: 814ad9cadd8f

Provenance: formalization of a published result. Source: arXiv:2612.40442 Section 1

A face w is a maximal face of the complex of σ-avoiding injective words over {1, ..., n} if w is in the complex and no other face in the complex strictly contains w as a sublist.
-/

/-- A maximal face in the complex of σ-avoiding injective words. -/
def is_maximal_injective_word_face (n : ℕ) (σ : List ℕ) (w : List ℕ) : Prop :=
  (w.Nodup ∧ w.all (fun x => 1 ≤ x && x ≤ n) = true ∧ avoids_pattern σ w = true) ∧
  ∀ w' : List ℕ, (w'.Nodup ∧ w'.all (fun x => 1 ≤ x && x ≤ n) = true ∧ avoids_pattern σ w' = true) →
    w.Sublist w' → w' = w
