import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# is_valuation_consistent

Topic: social_choice   Node: a73493a901f2

Provenance: formalization of a published result. Source: arXiv:2612.16854:140

For a natural number n, a valuation profile v : Fin n → Fin n → NNReal is consistent with a family of linear orders succ : Fin n → LinearOrder (Fin n) if for every agent i : Fin n and all items a, b : Fin n, whenever b ≤ a according to the linear order succ i, we have v i b ≤ v i a in NNReal.
-/

/-- Consistency of a valuation profile with ordinal rankings. -/
def is_valuation_consistent (n : ℕ) (v : Fin n → Fin n → NNReal) (succ : Fin n → LinearOrder (Fin n)) : Prop := ∀ (i : Fin n) (a b : Fin n), @LE.le (Fin n) (succ i).toLE b a → v i b ≤ v i a
