import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_slot_accepts

Topic: fair_division   Node: c4e532dac0b3

Provenance: helper lemma. OP-7, first conditions stage. Assignment interpretation of partial EFX with floors. Compare arXiv:2612.45371, Theorem 9 and the jointly vacant pair threshold of Definition 5.

At floors f and slots X, bundle T meets the utility floor for agent i and covers every one-deletion value from slots indexed by J.
-/

def efx_slot_accepts {n m : ℕ} (u : Fin n → Fin m → ℝ) (f : Fin n → ℝ)
    (X : Fin n → Finset (Fin m)) (J : Finset (Fin n)) (i : Fin n) (T : Finset (Fin m)) : Prop :=
  f i ≤ additive_valuation (u i) T ∧
    ∀ j ∈ J, ∀ g ∈ X j,
      additive_valuation (u i) ((X j).erase g) ≤ additive_valuation (u i) T
