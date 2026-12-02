import AFTD.Prelude

/-!
# finite_symmetric_exchange_preserves_optimality

Topic: algorithms   Node: 798d1df6b3a0

Provenance: helper lemma. Helper for OP-2680, https://arxiv.org/abs/2611.40522.

For an equicardinal family of finite sets with symmetric exchange, a member that minimizes one real-valued additive weight also minimizes every additive weight with the same pairwise ordering.
-/

theorem finite_symmetric_exchange_preserves_optimality
    {E : Type*} [Fintype E] [DecidableEq E] (B : Finset E → Prop)
    (hexchange : ∀ A C, B A → B C → ∀ e ∈ A \ C,
      ∃ f ∈ C \ A, B (insert f (A.erase e)) ∧ B (insert e (C.erase f)))
    (hcard : ∀ A C, B A → B C → A.card = C.card)
    (w v : E → ℝ) (same : ∀ e f, w e < w f ↔ v e < v f)
    (T : Finset E) (hT : B T)
    (hmin : ∀ U, B U → (∑ e ∈ T, w e) ≤ ∑ e ∈ U, w e) :
    ∀ U, B U → (∑ e ∈ T, v e) ≤ ∑ e ∈ U, v e := by
  classical
  have main : ∀ k U, (T \ U).card ≤ k → B U → (∑ e ∈ T, v e) ≤ ∑ e ∈ U, v e := by
    intro k
    induction k with
    | zero =>
      intro U hdist hU
      have hsub : T ⊆ U := by
        have : T \ U = ∅ := Finset.card_eq_zero.mp (by omega)
        exact Finset.sdiff_eq_empty_iff_subset.mp this
      have heq : T = U := Finset.eq_of_subset_of_card_le hsub (by rw [hcard T U hT hU])
      rw [heq]
    | succ k ih =>
      intro U hdist hU
      by_cases hsub : T ⊆ U
      · have heq : T = U := Finset.eq_of_subset_of_card_le hsub (by rw [hcard T U hT hU])
        rw [heq]
      · obtain ⟨e,heT,heU⟩ := Finset.not_subset.mp hsub
        obtain ⟨f,hf,hexT,hexU⟩ := hexchange T U hT hU e (Finset.mem_sdiff.mpr ⟨heT,heU⟩)
        have hfU : f ∈ U := (Finset.mem_sdiff.mp hf).1
        have hfT : f ∉ T := (Finset.mem_sdiff.mp hf).2
        have hwe : w e ≤ w f := by
          have hh := hmin (insert f (T.erase e)) hexT
          have hs : (∑ x ∈ T.erase e, w x) + w e = ∑ x ∈ T, w x := Finset.sum_erase_add _ _ heT
          have hn : f ∉ T.erase e := fun hx => hfT (Finset.mem_of_mem_erase hx)
          rw [Finset.sum_insert hn] at hh
          linarith
        have hve : v e ≤ v f := by
          by_contra h
          have hv : v f < v e := lt_of_not_ge h
          have hw : w f < w e := (same f e).mpr hv
          linarith
        let U' := insert e (U.erase f)
        have hss : T \ U' ⊂ T \ U := by
          apply Finset.ssubset_iff_subset_ne.mpr
          constructor
          · intro x hx
            obtain ⟨hxT, hxU'⟩ := Finset.mem_sdiff.mp hx
            refine Finset.mem_sdiff.mpr ⟨hxT, ?_⟩
            intro hxU
            have hxf : x ≠ f := by
              intro h
              subst x
              exact hfT hxT
            apply hxU'
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxf,hxU⟩)
          · intro heq
            have he : e ∈ T \ U := Finset.mem_sdiff.mpr ⟨heT,heU⟩
            rw [← heq] at he
            simp [U'] at he
        have hdist' : (T \ U').card ≤ k := by
          have := Finset.card_lt_card hss
          omega
        have hprev := ih U' hdist' hexU
        have hs : (∑ x ∈ U.erase f, v x) + v f = ∑ x ∈ U, v x := Finset.sum_erase_add _ _ hfU
        have hn : e ∉ U.erase f := fun hx => heU (Finset.mem_of_mem_erase hx)
        have hU' : (∑ x ∈ U', v x) = v e + ∑ x ∈ U.erase f, v x := Finset.sum_insert hn
        linarith
  intro U hU
  exact main _ U le_rfl hU
