import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxJointVacancy
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_joint_vacancy_maximum

Topic: fair_division   Node: 45a74899688b

Provenance: helper lemma. OP-7. General number of agents, arXiv:2612.45371 §3, Definition 5 and Proposition 6(iii,iv). The free slots are indexed by the unseated agents.

Given any jointly vacant pair, there is a jointly vacant pair maximizing the smaller of its two values to the distinguished agent.
-/

theorem efx_joint_vacancy_maximum {n m : ℕ} (u : Fin n → Fin m → ℝ) (r : Fin n)
    (h : ∃ A B, efx_joint_vacancy u r A B) :
    ∃ A B, efx_joint_vacancy u r A B ∧
      ∀ P Q, efx_joint_vacancy u r P Q →
        min (additive_valuation (u r) P) (additive_valuation (u r) Q) ≤
        min (additive_valuation (u r) A) (additive_valuation (u r) B) := by
  classical
  let V := additive_valuation (u r)
  let S := Finset.univ.filter (fun p : Finset (Fin m) × Finset (Fin m) =>
    efx_joint_vacancy u r p.1 p.2)
  obtain ⟨A,B,hAB⟩ := h
  obtain ⟨⟨P,Q⟩,hp,hm⟩ := S.exists_max_image (fun p => min (V p.1) (V p.2))
    ⟨(A,B), Finset.mem_filter.mpr ⟨Finset.mem_univ _,hAB⟩⟩
  exact ⟨P,Q,(Finset.mem_filter.mp hp).2,fun C D hCD =>
    hm (C,D) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hCD⟩)⟩
