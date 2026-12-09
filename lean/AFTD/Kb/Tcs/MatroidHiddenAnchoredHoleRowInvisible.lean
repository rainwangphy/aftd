import AFTD.Prelude

/-!
# matroid_hidden_anchored_hole_row_invisible

Topic: algorithms   Node: e0474d90edf6

Provenance: helper lemma. Soundness helper for matroid_hidden_anchored_balanced_randomized_linear and matroid_hidden_anchored_uniform_positive_linear (hidden anchored classes, raw independence oracle): certificates that a row is coloured which hold for every assignment, so a tree that accepts only after seeing them rejects every assignment with a hole.

Let g assign to each of t rows a colour in Fin k or no colour, and let o be the raw oracle of g on finite subsets Q of Fin k ⊕ Fin t: o Q is true exactly when at most one colour a has its anchor Sum.inl a in Q and every row of colour a in Q. If row i is uncoloured (g i = none), then adding Sum.inr i to any query Q does not change the answer: o (insert (Sum.inr i) Q) = o Q.
-/

theorem matroid_hidden_anchored_hole_row_invisible {k t : ℕ}
    (g : Fin t → Option (Fin k)) (o : Finset (Fin k ⊕ Fin t) → Bool)
    (ho : ∀ Q, o Q = true ↔ (Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
      ∀ i : Fin t, g i = some a → Sum.inr i ∈ Q).card ≤ 1)
    (i : Fin t) (hi : g i = none) (Q : Finset (Fin k ⊕ Fin t)) :
    o (insert (Sum.inr i) Q) = o Q := by
  have key : (Finset.univ.filter fun a : Fin k => Sum.inl a ∈ insert (Sum.inr i) Q ∧
      ∀ j : Fin t, g j = some a → Sum.inr j ∈ insert (Sum.inr i) Q) =
      (Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
      ∀ j : Fin t, g j = some a → Sum.inr j ∈ Q) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      reduceCtorEq, false_or, Sum.inr.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun j hj => ?_⟩
      rcases h2 j hj with h | h
      · rw [h, hi] at hj; exact absurd hj (by simp)
      · exact h
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun j hj => Or.inr (h2 j hj)⟩
  have h1 := ho (insert (Sum.inr i) Q)
  have h2 := ho Q
  rw [key] at h1
  exact Bool.eq_iff_iff.2 (h1.trans h2.symm)
