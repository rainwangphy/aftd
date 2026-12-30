import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_seated

Topic: fair_division   Node: 16f1b66a0979

Provenance: helper lemma. OP-7. General number of agents, arXiv:2612.45371 §3, Definition 5 and Proposition 6(iii,iv). The free slots are indexed by the unseated agents.

Agent i accepts the assigned bundle after comparison with every other bundle after any one deletion.
-/

def efx_seated {n m : ℕ} (u : Fin n → Fin m → ℝ) (σ : Fin m → Fin n) (i : Fin n) : Prop :=
  ∀ j, i ≠ j → ∀ g ∈ bundle_of σ j,
    additive_valuation (u i) ((bundle_of σ j).erase g) ≤ additive_valuation (u i) (bundle_of σ i)
