import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# finite_holder_threshold_iff

Topic: fair_division   Node: e50b587def12

Provenance: helper lemma. Helper for efx_column_failure_iff in IN-3724, OP-7. The comparison thresholds in the OP-4191 technique note give a finite set of holder costs.

Each of finitely many options has an owner among n agents, a real cost and a closed downward closed set of eligible real vectors. Each agent owns an option eligible everywhere. Given a vector b, some vector t at least b admits no eligible option costing at most its owner's coordinate if and only if at some vector s strictly above b in every coordinate each agent owns such an affordable eligible option and every affordable eligible option costs exactly its owner's coordinate.
-/

theorem finite_holder_threshold_iff {n : ℕ} {α : Type} [Finite α]
    (owner : α → Fin n) (cost : α → ℝ) (P : α → (Fin n → ℝ) → Prop)
    (hmono : ∀ a, Antitone (P a))
    (hclosed : ∀ a, IsClosed {t | P a t})
    (hfree : ∀ i, ∃ a, owner a = i ∧ ∀ t, P a t)
    (b : Fin n → ℝ) :
    (∃ t : Fin n → ℝ, b ≤ t ∧ ¬ ∃ a, P a t ∧ cost a ≤ t (owner a)) ↔
    (∃ s : Fin n → ℝ, (∀ i, b i < s i) ∧
      (∀ i, ∃ a, owner a = i ∧ P a s ∧ cost a ≤ s i) ∧
      ∀ a, P a s → cost a ≤ s (owner a) → cost a = s (owner a)) := by
  classical
  constructor
  · rintro ⟨t, hbt, hf⟩
    have bound (a : α) (ha : P a t) : t (owner a) < cost a := by
      exact lt_of_not_ge (fun h => hf ⟨a, ha, h⟩)
    let price (f : Fin n → α) := fun i => cost (f i)
    let S : Set (Fin n → α) :=
      {f | t ≤ price f ∧ ∀ i, owner (f i) = i ∧ P (f i) (price f)}
    have hS : S.Nonempty := by
      choose f ho hp using hfree
      refine ⟨f, fun i => ?_, fun i => ⟨ho i, hp i _⟩⟩
      simpa only [ho] using (bound (f i) (hp i t)).le
    obtain ⟨f, hfS, hmin⟩ := Set.Finite.exists_minimalFor price S
      (Set.toFinite _) hS
    obtain ⟨ht, hex⟩ := hfS
    refine ⟨price f, fun i => ?_, fun i => ⟨f i, (hex i).1, (hex i).2, le_rfl⟩, ?_⟩
    · have h := bound (f i) (hmono _ ht (hex i).2)
      rw [(hex i).1] at h
      exact (hbt i).trans_lt h
    · intro a ha hc
      let f' := Function.update f (owner a) a
      have hle : price f' ≤ price f := by
        intro i
        by_cases h : i = owner a
        · subst i
          simpa only [price, f', Function.update_self] using hc
        · simp only [price, f', Function.update_of_ne h, le_refl]
      have hS' : f' ∈ S := by
        constructor
        · intro i
          by_cases h : i = owner a
          · subst i
            simpa only [price, f', Function.update_self] using
              (bound a (hmono a ht ha)).le
          · simpa only [price, f', Function.update_of_ne h] using ht i
        · intro i
          by_cases h : i = owner a
          · subst i
            rw [show f' (owner a) = a from Function.update_self _ _ _]
            exact ⟨rfl, hmono a hle ha⟩
          · rw [show f' i = f i from Function.update_of_ne h _ _]
            exact ⟨(hex i).1, hmono _ hle (hex i).2⟩
      apply le_antisymm hc
      simpa only [price, f', Function.update_self] using hmin hS' hle (owner a)
  · rintro ⟨s, hbs, -, htight⟩
    by_contra h
    push Not at h
    let drop (e : ℝ) := fun i => max (b i) (s i - e)
    have hcont : Continuous drop := by unfold drop; fun_prop
    have hc : IsClosed {e : ℝ | ∃ a, P a (drop e) ∧ cost a < s (owner a)} := by
      simp only [Set.ofPred_exists]
      apply isClosed_iUnion_of_finite
      intro a
      exact ((hclosed a).preimage hcont).inter isClosed_const
    have hsub : Set.Ioi (0 : ℝ) ⊆ {e : ℝ | ∃ a, P a (drop e) ∧ cost a < s (owner a)} := by
      intro e he
      obtain ⟨a, ha, hc'⟩ := h (drop e) (fun i => le_max_left _ _)
      exact ⟨a, ha, hc'.trans_lt (max_lt (hbs _) (sub_lt_self _ he))⟩
    have hz : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
      rw [closure_Ioi]
      exact (show (0 : ℝ) ≤ 0 from le_rfl)
    obtain ⟨a, ha, hlt⟩ := closure_minimal hsub hc hz
    have h0 : drop 0 = s := by
      funext i
      simp only [drop, sub_zero, max_eq_right (hbs i).le]
    rw [h0] at ha
    exact hlt.ne (htight a ha hlt.le)
