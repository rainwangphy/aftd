import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GMMExecution
import AFTD.Kb.GameTheoryEconomics.GmmIsCaseA
import AFTD.Kb.GameTheoryEconomics.GmmIsCaseB
import AFTD.Kb.GameTheoryEconomics.GmmIsCaseC

/-!
# gmm_edge_partition

Topic: social_choice   Node: 0f932f697d62

Provenance: helper lemma. arXiv:2612.16854 Lemma 3.2

For any execution E : GMMExecution Agent Item, agent i : Agent, and item a : Item, the pair (i, a) satisfies at least one of gmm_is_case_A E i a, gmm_is_case_B E i a, or gmm_is_case_C E i a, and no two of these conditions hold simultaneously.
-/

/-- Every agent-item pair satisfies exactly one of Case (A), Case (B), or Case (C). -/
theorem gmm_edge_partition {Agent Item : Type*} (E : GMMExecution Agent Item) (i : Agent) (a : Item) :
    (gmm_is_case_A E i a ∨ gmm_is_case_B E i a ∨ gmm_is_case_C E i a) ∧
    ¬(gmm_is_case_A E i a ∧ gmm_is_case_B E i a) ∧
    ¬(gmm_is_case_A E i a ∧ gmm_is_case_C E i a) ∧
    ¬(gmm_is_case_B E i a ∧ gmm_is_case_C E i a) := by
  unfold gmm_is_case_A gmm_is_case_B gmm_is_case_C
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases eq_or_ne (E.step_agent i) ⊤ with hx | hx
    · rcases eq_or_ne (E.step_item a) ⊤ with hy | hy
      · exact Or.inr (Or.inr ⟨hx, hy⟩)
      · exact Or.inr (Or.inl ⟨hy, by rw [hx]; exact lt_top_iff_ne_top.mpr hy⟩)
    · rcases lt_or_ge (E.step_item a) (E.step_agent i) with h | h
      · refine Or.inr (Or.inl ⟨?_, h⟩)
        intro hy; rw [hy] at h; exact absurd h (WithTop.not_top_lt _)
      · exact Or.inl ⟨hx, h⟩
  · rintro ⟨⟨-, hxy⟩, -, hyx⟩
    exact absurd hxy (not_le.mpr hyx)
  · rintro ⟨⟨hx, -⟩, hx', -⟩
    exact hx hx'
  · rintro ⟨⟨hy, -⟩, -, hy'⟩
    exact hy hy'
