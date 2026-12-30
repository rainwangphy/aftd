import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxSeated
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# efx_joint_vacancy

Topic: fair_division   Node: 860dd14ca85e

Provenance: helper lemma. OP-7. General number of agents, arXiv:2612.45371 §3, Definition 5 and Proposition 6(iii,iv). The free slots are indexed by the unseated agents.

For distinguished agent r, two prescribed bundles can simultaneously occupy the free slots r and b, for some b distinct from r, while every other agent is seated.
-/

def efx_joint_vacancy {n m : ℕ} (u : Fin n → Fin m → ℝ) (r : Fin n)
    (A B : Finset (Fin m)) : Prop :=
  ∃ (σ : Fin m → Fin n) (b : Fin n), b ≠ r ∧ bundle_of σ r = A ∧ bundle_of σ b = B ∧
    ∀ i, i ≠ r → i ≠ b → efx_seated u σ i
