import AFTD.Prelude

/-!
# finite_threshold_embedding

Topic: graphs   Node: fb4b4dbeea5a

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. Transfer from odd labels to initial labels by divisibility.

For finite sets A and C with natural-valued demand d and capacity w, suppose for every k at least as many members of C have capacity at least k as members of A with demand at least k. Then there is an injection from A into C meeting every demand.
-/

theorem finite_threshold_embedding {α β : Type} (A : Finset α) (C : Finset β)
    (d : α → ℕ) (w : β → ℕ)
    (h : ∀ k : ℕ, (A.filter fun i => k ≤ d i).card ≤
      (C.filter fun j => k ≤ w j).card) :
    ∃ f : A → β, Function.Injective f ∧ ∀ i : A, f i ∈ C ∧ d i.val ≤ w (f i) := by
  classical
  let N (i : A) := C.filter fun j => d i.val ≤ w j
  have cond : ∀ U : Finset A, U.card ≤ (U.biUnion N).card := by
    intro U
    rcases U.eq_empty_or_nonempty with hU | hU
    · simp [hU]
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image U (fun i => d i.val) hU
    refine le_trans ?_ ((h (d i.val)).trans ?_)
    · apply Finset.card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      exact fun j hj => Finset.mem_filter.mpr ⟨j.property, hmin j hj⟩
    · exact Finset.card_le_card fun j hj => Finset.mem_biUnion.mpr ⟨i,hi,hj⟩
  obtain ⟨f,hf,hw⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp cond
  exact ⟨f, hf, fun i => Finset.mem_filter.mp (hw i)⟩
