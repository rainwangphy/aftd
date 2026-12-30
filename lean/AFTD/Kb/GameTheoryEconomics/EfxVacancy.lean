import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxSeated
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# efx_vacancy

Topic: fair_division   Node: 65852bab760a

Provenance: helper lemma. OP-7. General number of agents, arXiv:2612.45371 §3, Definition 5 and Proposition 6(iii,iv). The free slots are indexed by the unseated agents.

A prescribed bundle can occupy slot r in an assignment seating all other agents.
-/

def efx_vacancy {n m : ℕ} (u : Fin n → Fin m → ℝ) (r : Fin n)
    (A : Finset (Fin m)) : Prop :=
  ∃ σ, bundle_of σ r = A ∧ ∀ i, i ≠ r → efx_seated u σ i
