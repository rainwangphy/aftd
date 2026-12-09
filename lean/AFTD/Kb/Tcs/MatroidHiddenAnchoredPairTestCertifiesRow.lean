import AFTD.Prelude

/-!
# matroid_hidden_anchored_pair_test_certifies_row

Topic: algorithms   Node: e0ab7b345763

Provenance: helper lemma. Soundness helper for matroid_hidden_anchored_balanced_randomized_linear and matroid_hidden_anchored_uniform_positive_linear (hidden anchored classes, raw independence oracle): certificates that a row is coloured which hold for every assignment, so a tree that accepts only after seeing them rejects every assignment with a hole.

With g and its raw oracle o as before, let a ≠ b be two colours and i a row. If the query consisting of the two anchors Sum.inl a, Sum.inl b and every row except i is answered true, then g i = some a or g i = some b.
-/

theorem matroid_hidden_anchored_pair_test_certifies_row {k t : ℕ}
    (g : Fin t → Option (Fin k)) (o : Finset (Fin k ⊕ Fin t) → Bool)
    (ho : ∀ Q, o Q = true ↔ (Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
      ∀ i : Fin t, g i = some a → Sum.inr i ∈ Q).card ≤ 1)
    (i : Fin t) (a b : Fin k) (hab : a ≠ b)
    (h : o ({Sum.inl a, Sum.inl b} ∪ (Finset.univ.erase i).image Sum.inr) = true) :
    g i = some a ∨ g i = some b := by
  by_contra hne
  rw [not_or] at hne
  rw [ho] at h
  have hsub : ({a, b} : Finset (Fin k)) ⊆ Finset.univ.filter fun c : Fin k =>
      Sum.inl c ∈ ({Sum.inl a, Sum.inl b} ∪ (Finset.univ.erase i).image Sum.inr :
        Finset (Fin k ⊕ Fin t)) ∧
      ∀ j : Fin t, g j = some c → Sum.inr j ∈ ({Sum.inl a, Sum.inl b} ∪
        (Finset.univ.erase i).image Sum.inr : Finset (Fin k ⊕ Fin t)) := by
    intro c hc
    rw [Finset.mem_insert, Finset.mem_singleton] at hc
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, fun j hj => ?_⟩
    · rcases hc with rfl | rfl <;> simp
    · have hji : j ≠ i := by
        rintro rfl
        rcases hc with rfl | rfl
        · exact hne.1 hj
        · exact hne.2 hj
      simp [hji]
  have := Finset.card_le_card hsub
  rw [Finset.card_pair hab] at this
  omega
