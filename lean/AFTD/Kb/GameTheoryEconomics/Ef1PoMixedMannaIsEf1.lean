import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# ef1_po_mixed_manna_is_ef1

Topic: fair_division   Node: 2bce38b66976

Provenance: helper lemma. step towards ef1_po_mixed_manna_exists

Union-removal EF1 for additive valuations with arbitrary real item values: no agent i envies agent j beyond one item, where the removed item may lie in either bundle.
-/

/-- Union-removal EF1 for additive valuations with arbitrary real item values: for all i, j either i does not envy j, or some item g of A_i ∪ A_j can be removed from both bundles to end the envy. -/
def ef1_po_mixed_manna_is_ef1 {n m : ℕ} (v : Fin n → Fin m → ℝ) (a : Fin m → Fin n) : Prop := ∀ i j : Fin n,
    additive_valuation (v i) (bundle_of a j) ≤ additive_valuation (v i) (bundle_of a i) ∨
      ∃ g ∈ bundle_of a i ∪ bundle_of a j,
        additive_valuation (v i) ((bundle_of a j).erase g) ≤
          additive_valuation (v i) ((bundle_of a i).erase g)
