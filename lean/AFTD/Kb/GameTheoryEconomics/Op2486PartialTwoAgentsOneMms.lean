import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsAlphaMmsGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# op_2486_partial_two_agents_one_mms

Topic: fair_division   Node: fcf43038bdf7

Provenance: formalization of a published result. Source: arXiv:2609.15085

For two agents with nonnegative additive valuations u over any finite number of indivisible goods m, there exists a complete 1-MMS allocation σ.
-/

private lemma op_2486_partial_two_agents_one_mms_bundle_sum (m : ℕ) (g : Fin m → ℝ) (Q : Fin m → Fin 2) :
    additive_valuation g (bundle_of Q 0) + additive_valuation g (bundle_of Q 1) = ∑ x, g x := by
  have h0 : additive_valuation g (bundle_of Q 0) = ∑ x, if Q x = 0 then g x else 0 := by
    simp [additive_valuation, bundle_of, Finset.sum_filter]
  have h1 : additive_valuation g (bundle_of Q 1) = ∑ x, if Q x = 1 then g x else 0 := by
    simp [additive_valuation, bundle_of, Finset.sum_filter]
  rw [h0, h1, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have hcases : Q x = 0 ∨ Q x = 1 := by omega
  rcases hcases with h | h <;> simp [h]

private lemma op_2486_partial_two_agents_one_mms_bundle_rev (m : ℕ) (P : Fin m → Fin 2) (i : Fin 2) :
    bundle_of (fun x => Fin.rev (P x)) i = bundle_of P (Fin.rev i) := by
  ext x
  simp only [bundle_of, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have := congrArg Fin.rev h
    simpa using this
  · intro h
    rw [h, Fin.rev_involutive]

/-- Two agents with nonnegative additive valuations always admit a complete 1-MMS allocation. -/
theorem op_2486_partial_two_agents_one_mms (m : ℕ) (u : Fin 2 → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g) :
    ∃ σ : Fin m → Fin 2, is_alpha_mms_goods 1 u σ := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Fin m → Fin 2,
      ∀ k : Fin 2, maximin_share (additive_valuation (u 0)) 2 ≤ additive_valuation (u 0) (bundle_of P k) := by
    obtain ⟨P, hP⟩ := exists_eq_ciSup_of_finite
      (f := fun P : Fin m → Fin 2 => ⨅ k : Fin 2, additive_valuation (u 0) (bundle_of P k))
    refine ⟨P, fun k => ?_⟩
    have h1 : maximin_share (additive_valuation (u 0)) 2
        = ⨅ k : Fin 2, additive_valuation (u 0) (bundle_of P k) := by
      show (⨆ P : Fin m → Fin 2, ⨅ k : Fin 2, additive_valuation (u 0) (bundle_of P k)) = _
      rw [← hP]
    rw [h1]
    exact ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) k
  have hb : maximin_share (additive_valuation (u 1)) 2 ≤ (∑ x, u 1 x) / 2 := by
    show (⨆ P : Fin m → Fin 2, ⨅ k : Fin 2, additive_valuation (u 1) (bundle_of P k)) ≤ _
    apply ciSup_le
    intro Q
    have h0 : (⨅ k : Fin 2, additive_valuation (u 1) (bundle_of Q k))
        ≤ additive_valuation (u 1) (bundle_of Q 0) :=
      ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) 0
    have h1 : (⨅ k : Fin 2, additive_valuation (u 1) (bundle_of Q k))
        ≤ additive_valuation (u 1) (bundle_of Q 1) :=
      ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) 1
    have hsum := op_2486_partial_two_agents_one_mms_bundle_sum m (u 1) Q
    linarith
  have hmax : maximin_share (additive_valuation (u 1)) 2 ≤
      max (additive_valuation (u 1) (bundle_of P 0)) (additive_valuation (u 1) (bundle_of P 1)) := by
    have hsum := op_2486_partial_two_agents_one_mms_bundle_sum m (u 1) P
    have h1 : additive_valuation (u 1) (bundle_of P 0) ≤
        max (additive_valuation (u 1) (bundle_of P 0)) (additive_valuation (u 1) (bundle_of P 1)) :=
      le_max_left _ _
    have h2 : additive_valuation (u 1) (bundle_of P 1) ≤
        max (additive_valuation (u 1) (bundle_of P 0)) (additive_valuation (u 1) (bundle_of P 1)) :=
      le_max_right _ _
    linarith
  by_cases hcase : maximin_share (additive_valuation (u 1)) 2 ≤ additive_valuation (u 1) (bundle_of P 1)
  · refine ⟨P, fun i => ?_⟩
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · simpa using hP 0
    · simpa using hcase
  · have hcase' : additive_valuation (u 1) (bundle_of P 1) < maximin_share (additive_valuation (u 1)) 2 := not_le.mp hcase
    have hA : maximin_share (additive_valuation (u 1)) 2 ≤ additive_valuation (u 1) (bundle_of P 0) := by
      rcases le_total (additive_valuation (u 1) (bundle_of P 0)) (additive_valuation (u 1) (bundle_of P 1)) with h | h
      · rw [max_eq_right h] at hmax
        linarith
      · rw [max_eq_left h] at hmax
        exact hmax
    refine ⟨fun x => Fin.rev (P x), fun i => ?_⟩
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · have hb0 : bundle_of (fun x => Fin.rev (P x)) (0 : Fin 2) = bundle_of P 1 := by
        rw [op_2486_partial_two_agents_one_mms_bundle_rev m P 0]
        rfl
      rw [hb0]
      simpa using hP 1
    · have hb1 : bundle_of (fun x => Fin.rev (P x)) (1 : Fin 2) = bundle_of P 0 := by
        rw [op_2486_partial_two_agents_one_mms_bundle_rev m P 1]
        rfl
      rw [hb1]
      simpa using hA
