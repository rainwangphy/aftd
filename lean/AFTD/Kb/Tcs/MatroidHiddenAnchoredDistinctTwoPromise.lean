import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidIndepQueryTree

/-!
# matroid_hidden_anchored_distinct_two_promise

Topic: algorithms   Node: 69eca3a710cf

Provenance: helper lemma. Balanced supplied-anchor hidden-class restriction of OP-1998 (arXiv:2611.23624); experiment 46326.

With k≥2 named anchors and k rows, two fixed raw queries accept every assignment using each color exactly once and reject every assignment with a hole. Fully colored nonuniform assignments are outside the promise and may also be accepted.
-/

theorem matroid_hidden_anchored_distinct_two_promise
    (k : ℕ) (hk : 2 ≤ k) (x y : Fin k) (hxy : x ≠ y)
    (g : Fin k → Option (Fin k)) (o : Finset (Fin k ⊕ Fin k) → Bool)
    (raw : ∀ Q, o Q=true ↔ (Finset.univ.filter fun z : Fin k => Sum.inl z ∈ Q ∧
      ∀ i : Fin k, g i=some z → Sum.inr i ∈ Q).card ≤ 1) :
    let Qx : Finset (Fin k ⊕ Fin k) :=
      (Finset.univ : Finset (Fin k)).image Sum.inl ∪ {Sum.inr x}
    let Qy : Finset (Fin k ⊕ Fin k) :=
      (Finset.univ : Finset (Fin k)).image Sum.inl ∪ {Sum.inr y}
    ((∀ c : Fin k, (Finset.univ.filter fun i => g i=some c).card=1) →
      (o Qx=true ∧ o Qy=true)) ∧
    ((∃ i : Fin k, g i=none) → (o Qx=false ∨ o Qy=false)) := by
  intro Qx Qy
  have hfilt (w : Fin k) :
      (Finset.univ.filter fun z : Fin k =>
        Sum.inl z ∈ ((Finset.univ : Finset (Fin k)).image Sum.inl ∪ {Sum.inr w}) ∧
        ∀ i : Fin k, g i = some z → Sum.inr i ∈ ((Finset.univ : Finset (Fin k)).image Sum.inl ∪ {Sum.inr w})) =
      Finset.univ.filter (fun z : Fin k => ∀ i : Fin k, g i = some z → i = w) := by
    apply Finset.filter_congr
    intro z _
    simp
  have h_o_true (w : Fin k)
      (h : ∀ c : Fin k, (Finset.univ.filter fun i => g i = some c).card = 1) :
      o ((Finset.univ : Finset (Fin k)).image Sum.inl ∪ {Sum.inr w}) = true := by
    rw [raw, hfilt]
    rw [Finset.card_le_one_iff]
    intro a b ha hb
    rw [Finset.mem_filter] at ha hb
    have h1 : ∃ i, g i = some a := by
      have hc := h a
      have hne : (Finset.univ.filter fun i => g i = some a).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        rw [he, Finset.card_empty] at hc
        omega
      rcases hne with ⟨i, hi⟩
      rw [Finset.mem_filter] at hi
      exact ⟨i, hi.2⟩
    have h2 : ∃ j, g j = some b := by
      have hc := h b
      have hne : (Finset.univ.filter fun i => g i = some b).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        rw [he, Finset.card_empty] at hc
        omega
      rcases hne with ⟨j, hj⟩
      rw [Finset.mem_filter] at hj
      exact ⟨j, hj.2⟩
    rcases h1 with ⟨i, hi⟩
    rcases h2 with ⟨j, hj⟩
    have i_eq_w : i = w := ha.2 i hi
    have j_eq_w : j = w := hb.2 j hj
    subst i_eq_w j_eq_w
    rw [hi] at hj
    injection hj
  have h_filter_ge_two (w i0 : Fin k) (hwi0 : w ≠ i0) (hgi0 : g i0 = none) :
      2 ≤ (Finset.univ.filter fun z : Fin k => ∀ i : Fin k, g i = some z → i = w).card := by
    let p (z : Fin k) : Prop := ∀ i : Fin k, g i = some z → i = w
    let S : Finset (Fin k) := Finset.univ.filter p
    change 2 ≤ S.card
    let f (i : Fin k) : Fin k := (g i).getD w
    let A : Finset (Fin k) := (Finset.univ : Finset (Fin k)) \ {w, i0}
    have hA_card : A.card = k - 2 := by
      dsimp [A]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      rw [Finset.card_pair hwi0]
      rw [Finset.card_univ, Fintype.card_fin]
    have h_sub : ((Finset.univ : Finset (Fin k)).filter fun z => ¬ p z) ⊆ A.image f := by
      intro z hz
      rw [Finset.mem_filter] at hz
      have hnot := hz.2
      dsimp [p] at hnot
      obtain ⟨i, hgi, hne⟩ : ∃ i, g i = some z ∧ i ≠ w := by
        by_contra hc
        apply hnot
        intro i hgi
        by_contra hiw
        exact hc ⟨i, hgi, hiw⟩
      rw [Finset.mem_image]
      refine ⟨i, ?_, ?_⟩
      · rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨Finset.mem_univ _, hne, ?_⟩
        intro hi_eq
        subst hi_eq
        rw [hgi0] at hgi
        contradiction
      · dsimp [f]
        rw [hgi]
        rfl
    have h_le : ((Finset.univ : Finset (Fin k)).filter fun z => ¬ p z).card ≤ k - 2 := by
      have h1 := Finset.card_le_card h_sub
      have h2 := Finset.card_image_le (s := A) (f := f)
      omega
    have h_sum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k))) p
    have h_univ : (Finset.univ : Finset (Fin k)).card = k := by simp
    have h_eq : {a ∈ (Finset.univ : Finset (Fin k)) | ¬p a} =
        (Finset.filter (fun z => ¬p z) (Finset.univ : Finset (Fin k))) := rfl
    rw [h_eq] at h_sum
    change S.card + (Finset.filter (fun z => ¬p z) (Finset.univ : Finset (Fin k))).card =
      (Finset.univ : Finset (Fin k)).card at h_sum
    rw [h_univ] at h_sum
    omega
  have h_o_false (w i0 : Fin k) (hwi0 : w ≠ i0) (hgi0 : g i0 = none) :
      o ((Finset.univ : Finset (Fin k)).image Sum.inl ∪ {Sum.inr w}) = false := by
    have hge := h_filter_ge_two w i0 hwi0 hgi0
    have hraw := raw ((Finset.univ : Finset (Fin k)).image Sum.inl ∪ {Sum.inr w})
    rw [hfilt] at hraw
    cases h_bool : o ((Finset.univ : Finset (Fin k)).image Sum.inl ∪ {Sum.inr w})
    · rfl
    · rw [hraw] at h_bool
      omega
  constructor
  · intro h
    exact ⟨h_o_true x h, h_o_true y h⟩
  · intro ⟨i0, hi0⟩
    by_cases hx : x = i0
    · right
      have hy : y ≠ i0 := by subst hx; exact hxy.symm
      exact h_o_false y i0 hy hi0
    · left
      exact h_o_false x i0 hx hi0
