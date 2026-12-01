import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidIndepQueryTree

/-!
# matroid_hidden_anchor_sentinel_recovery

Topic: algorithms   Node: a5515235896c

Provenance: helper lemma. Raw hidden-class oracle model for OP-1998 (arXiv:2611.23624), with named anchor representatives.

With at least three named anchors, fix distinct labels a,b,c. For any extra row x, query all rows except x with just anchors a,b, then with just anchors a,c. Both raw answers are true exactly when row x has color a, including when x may be uncolored. Thus two tests per row recover the full a-class and supply a complete sentinel.
-/

theorem matroid_hidden_anchor_sentinel_recovery_pair
    (k t : ℕ) (u v : Fin k) (huv : u ≠ v)
    (g : Fin t → Option (Fin k)) (o : Finset (Fin k ⊕ Fin t) → Bool)
    (raw : ∀ Q, o Q = true ↔ (Finset.univ.filter fun z : Fin k => Sum.inl z ∈ Q ∧
      ∀ i : Fin t, g i = some z → Sum.inr i ∈ Q).card ≤ 1)
    (x : Fin t) :
    o ({Sum.inl u, Sum.inl v} ∪ (Finset.univ.erase x).image Sum.inr) = true ↔
      (g x = some u ∨ g x = some v) := by
  set Q : Finset (Fin k ⊕ Fin t) := {Sum.inl u, Sum.inl v} ∪ (Finset.univ.erase x).image Sum.inr
  rw [raw Q]
  have hfilt : (Finset.univ.filter fun z : Fin k => Sum.inl z ∈ Q ∧
      ∀ i : Fin t, g i = some z → Sum.inr i ∈ Q) =
    ({u, v} : Finset (Fin k)).filter (fun z => g x ≠ some z) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    have h1 : Sum.inl z ∈ Q ↔ z = u ∨ z = v := by
      dsimp [Q]; simp
    have h2 : (∀ i : Fin t, g i = some z → Sum.inr i ∈ Q) ↔ g x ≠ some z := by
      dsimp [Q]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_erase, Finset.mem_univ, and_true]
      simp only [Sum.inr.injEq, reduceCtorEq, false_or]
      constructor
      · intro h hgx
        obtain ⟨a, hne, rfl⟩ := h x hgx
        exact hne rfl
      · intro h i hgi
        refine ⟨i, fun hix => h (hix ▸ hgi), rfl⟩
    rw [h1, h2, and_comm]
  rw [hfilt]
  constructor
  · intro h
    by_contra hnot
    obtain ⟨h1, h2⟩ := not_or.mp hnot
    have hu : u ∈ ({u, v} : Finset (Fin k)).filter (fun z => g x ≠ some z) := by
      simp [h1]
    have hv : v ∈ ({u, v} : Finset (Fin k)).filter (fun z => g x ≠ some z) := by
      simp [h2]
    have hsub : {u, v} ⊆ ({u, v} : Finset (Fin k)).filter (fun z => g x ≠ some z) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hcard : ({u, v} : Finset (Fin k)).card ≤ (({u, v} : Finset (Fin k)).filter (fun z => g x ≠ some z)).card :=
      Finset.card_le_card hsub
    rw [Finset.card_pair huv] at hcard
    omega
  · rintro (h | h)
    · have : ({u, v} : Finset (Fin k)).filter (fun z => g x ≠ some z) ⊆ {v} := by
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · exfalso; exact hz.2 h
        · simp
      exact (Finset.card_le_card this).trans (by simp)
    · have : ({u, v} : Finset (Fin k)).filter (fun z => g x ≠ some z) ⊆ {u} := by
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · simp
        · exfalso; exact hz.2 h
      exact (Finset.card_le_card this).trans (by simp)

theorem matroid_hidden_anchor_sentinel_recovery
    (k t : ℕ) (a b c : Fin k) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (g : Fin t → Option (Fin k)) (o : Finset (Fin k ⊕ Fin t) → Bool)
    (raw : ∀ Q, o Q=true ↔ (Finset.univ.filter fun z : Fin k => Sum.inl z ∈ Q ∧
      ∀ i : Fin t, g i=some z → Sum.inr i ∈ Q).card ≤ 1)
    (x : Fin t) :
    let Qab : Finset (Fin k ⊕ Fin t) :=
      {Sum.inl a, Sum.inl b} ∪ (Finset.univ.erase x).image Sum.inr
    let Qac : Finset (Fin k ⊕ Fin t) :=
      {Sum.inl a, Sum.inl c} ∪ (Finset.univ.erase x).image Sum.inr
    (o Qab=true ∧ o Qac=true) ↔ g x=some a := by
  intro Qab Qac
  have hab_iff : o Qab = true ↔ (g x = some a ∨ g x = some b) :=
    matroid_hidden_anchor_sentinel_recovery_pair k t a b hab g o raw x
  have hac_iff : o Qac = true ↔ (g x = some a ∨ g x = some c) :=
    matroid_hidden_anchor_sentinel_recovery_pair k t a c hac g o raw x
  rw [hab_iff, hac_iff]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact h1
    · exact h1
    · exact h2
    · exfalso
      apply hbc
      have : some b = some c := h1.symm.trans h2
      exact Option.some_injective (Fin k) this
  · intro h
    exact ⟨Or.inl h, Or.inl h⟩
