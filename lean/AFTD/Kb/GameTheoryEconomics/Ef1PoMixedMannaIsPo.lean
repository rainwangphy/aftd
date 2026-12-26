import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# ef1_po_mixed_manna_is_po

Topic: fair_division   Node: cea1b31a41c5

Provenance: helper lemma. step towards ef1_po_mixed_manna_exists

Pareto optimality for additive valuations with arbitrary real item values: no complete allocation weakly improves every agent's value and strictly improves one.
-/

/-- Pareto optimality for additive valuations with arbitrary real item values: no complete allocation weakly improves every agent's value and strictly improves one. -/
def ef1_po_mixed_manna_is_po {n m : ℕ} (v : Fin n → Fin m → ℝ) (a : Fin m → Fin n) : Prop := ¬ ∃ b : Fin m → Fin n,
      (∀ i : Fin n, additive_valuation (v i) (bundle_of a i) ≤ additive_valuation (v i) (bundle_of b i)) ∧
        ∃ i : Fin n, additive_valuation (v i) (bundle_of a i) < additive_valuation (v i) (bundle_of b i)
