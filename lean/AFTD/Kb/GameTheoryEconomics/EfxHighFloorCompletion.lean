import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxFailedCompletionFreePair
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.EfxJointVacancy
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.EfxSeated

/-!
# efx_high_floor_completion

Topic: fair_division   Node: fef59e404478

Provenance: helper lemma. OP-7, first conditions stage. Generalizes the use of jointly vacant bundles in arXiv:2612.45371 Definition 5 and Proposition 6 to detecting failed utility-preserving completions. Compare the partial EFX obstruction of arXiv:2002.05119, Table 3.

For any positive additive profile, a partial EFX allocation has a complete EFX allocation giving each agent at least her initial utility if, for all but at most one agent, the initial utility bounds the smaller value of every jointly vacant pair for that agent.
-/

theorem efx_high_floor_completion {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 < u i g) (X : Fin n → Finset (Fin m))
    (hd : is_partial_allocation X)
    (hs : ∀ i j, i ≠ j → ∀ g ∈ X j, additive_valuation (u i) ((X j).erase g) ≤
      additive_valuation (u i) (X i))
    (e : Fin n) (hk : ∀ i, i ≠ e → ∀ P Q, efx_joint_vacancy u i P Q →
      min (additive_valuation (u i) P) (additive_valuation (u i) Q) ≤ additive_valuation (u i) (X i)) :
    ∃ σ, is_efx_goods u σ ∧ ∀ i,
        additive_valuation (u i) (X i) ≤ additive_valuation (u i) (bundle_of σ i) := by
  by_contra hno
  obtain ⟨σ,a,ha,_,vac,lt,_⟩ := efx_failed_completion_free_pair u hu X hd hs hno e
  exact (not_lt_of_ge (hk a ha _ _ vac)) lt
