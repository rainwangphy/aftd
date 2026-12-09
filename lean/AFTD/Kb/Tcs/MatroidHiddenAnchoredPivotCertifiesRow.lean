import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidHiddenAnchoredHoleRowInvisible

/-!
# matroid_hidden_anchored_pivot_certifies_row

Topic: algorithms   Node: a2a0f210e329

Provenance: helper lemma. Soundness helper for matroid_hidden_anchored_balanced_randomized_linear and matroid_hidden_anchored_uniform_positive_linear (hidden anchored classes, raw independence oracle): certificates that a row is coloured which hold for every assignment, so a tree that accepts only after seeing them rejects every assignment with a hole.

With g and its raw oracle o as in matroid_hidden_anchored_hole_row_invisible: if a query Q is answered true and the query insert (Sum.inr i) Q is answered false, then row i is coloured (g i ≠ none).
-/

theorem matroid_hidden_anchored_pivot_certifies_row {k t : ℕ}
    (g : Fin t → Option (Fin k)) (o : Finset (Fin k ⊕ Fin t) → Bool)
    (ho : ∀ Q, o Q = true ↔ (Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
      ∀ i : Fin t, g i = some a → Sum.inr i ∈ Q).card ≤ 1)
    (i : Fin t) (Q : Finset (Fin k ⊕ Fin t))
    (h1 : o Q = true) (h2 : o (insert (Sum.inr i) Q) = false) : g i ≠ none := by
  intro hi
  rw [matroid_hidden_anchored_hole_row_invisible g o ho i hi Q, h1] at h2
  exact absurd h2 (by simp)
