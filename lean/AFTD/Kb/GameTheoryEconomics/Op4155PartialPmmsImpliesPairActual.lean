import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PairwiseMaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaPmmsGoods

/-!
# op_4155_partial_pmms_implies_pair_actual

Topic: fair_division   Node: ab769d4131cf

Provenance: helper lemma. arXiv:2612.06515, Pairwise Maximin Share and Its Epistemic Relaxation: Improved Approximations and Impossibilities

For three agents and any number m of indivisible goods, every complete 1-PMMS allocation σ gives any two prescribed distinct agents p and q actual pairwise maximin share fairness against all other agents.
-/

/-- A complete 1-PMMS allocation for three agents gives any two prescribed agents actual PMMS against all other agents. -/
theorem op_4155_partial_pmms_implies_pair_actual (m : ℕ)
    (u : Fin 3 → Fin m → ℝ) (σ : Fin m → Fin 3) (p q : Fin 3)
    (h_pmms : is_alpha_pmms_goods 1 u σ) :
    (∀ j : Fin 3, j ≠ p →
      pairwise_maximin_share (additive_valuation (u p)) (bundle_of σ p ∪ bundle_of σ j) ≤
        additive_valuation (u p) (bundle_of σ p)) ∧
    (∀ j : Fin 3, j ≠ q →
      pairwise_maximin_share (additive_valuation (u q)) (bundle_of σ q ∪ bundle_of σ j) ≤
        additive_valuation (u q) (bundle_of σ q)) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have h := h_pmms p j hj.symm
    rwa [one_mul] at h
  · have h := h_pmms q j hj.symm
    rwa [one_mul] at h
