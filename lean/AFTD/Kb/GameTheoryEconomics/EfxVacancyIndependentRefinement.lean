import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxIntegerIndependentPerturbation
import AFTD.Kb.GameTheoryEconomics.EfxJointVacancy
import AFTD.Kb.GameTheoryEconomics.EfxSeated
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# efx_vacancy_independent_refinement

Topic: fair_division   Node: 51ae71111290

Provenance: helper lemma. OP-7, first conditions stage for n ≥ 5. Transfer of the counterexamples to generic values in the sense of arXiv:2612.45371 Definition 1.

Every positive profile with distinct subset sums per row admits a positive profile without integer relations in any row that preserves all strict bundle comparisons in both directions, precisely the same complete EFX allocations, and precisely the same jointly vacant pairs for each distinguished agent.
-/

theorem efx_vacancy_independent_refinement {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 < u i g) (hd : ∀ i, Function.Injective (additive_valuation (u i))) :
    ∃ v : Fin n → Fin m → ℝ, (∀ i g, 0 < v i g) ∧
      (∀ i (z : Fin m → ℤ), (∑ g, (z g : ℝ) * v i g) = 0 → z = 0) ∧
      (∀ i S T, additive_valuation (u i) S < additive_valuation (u i) T ↔
        additive_valuation (v i) S < additive_valuation (v i) T) ∧
      (∀ σ, is_efx_goods u σ ↔ is_efx_goods v σ) ∧
      (∀ r A B, efx_joint_vacancy u r A B ↔ efx_joint_vacancy v r A B) := by
  obtain ⟨v,hv,hi,lt,_⟩ := efx_integer_independent_perturbation u hu 1 (by norm_num)
  have cmp (i S T) : additive_valuation (u i) S < additive_valuation (u i) T ↔
      additive_valuation (v i) S < additive_valuation (v i) T := by
    refine ⟨lt i S T,fun h => ?_⟩
    rcases lt_trichotomy (additive_valuation (u i) S) (additive_valuation (u i) T) with a|a|a
    · exact a
    · have e := hd i a
      exact (ne_of_lt h (congrArg _ e)).elim
    · exact (not_lt_of_gt h (lt i T S a)).elim
  have le (i S T) : additive_valuation (u i) S ≤ additive_valuation (u i) T ↔
      additive_valuation (v i) S ≤ additive_valuation (v i) T := by
    rw [← not_lt,← not_lt,cmp]
  refine ⟨v,fun i g => (hv i g).1,hi,cmp,?_,?_⟩
  · intro σ
    simp only [is_efx_goods,le]
  · intro r A B
    simp only [efx_joint_vacancy,efx_seated,le]
