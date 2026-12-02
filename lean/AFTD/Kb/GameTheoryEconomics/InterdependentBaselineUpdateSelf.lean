import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.InterdependentBaseline
import AFTD.Kb.Tcs.OrderIsoOfBijectiveOrderReflecting

/-!
# interdependent_baseline_update_self

Topic: mechanism_design   Node: 4811aad18386

Provenance: helper lemma. arXiv:2612.01633 Section 4 Proof of Theorem 4.1

Bidder i's own-minimum baseline valuation b_i(s) is independent of bidder i's own signal: replacing s_i with any signal s'_i leaves b_i unchanged.
-/

/-- Bidder i's own-minimum baseline is invariant to changes in bidder i's signal. -/
theorem interdependent_baseline_update_self {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ i, Preorder (S i)] [∀ i, OrderBot (S i)]
    (v : ι → ((k : ι) → S k) → ℝ) (i : ι) (s : (k : ι) → S k) (si' : S i) :
    interdependent_baseline v i (Function.update s i si') =
      interdependent_baseline v i s := by first | exact order_iso_of_bijective_order_reflecting | (apply order_iso_of_bijective_order_reflecting <;> assumption) | (apply order_iso_of_bijective_order_reflecting <;> simp_all) | simpa using order_iso_of_bijective_order_reflecting | (simp only [interdependent_baseline] at *; first | exact order_iso_of_bijective_order_reflecting | (apply order_iso_of_bijective_order_reflecting <;> assumption) | (apply order_iso_of_bijective_order_reflecting <;> simp_all) | simpa using order_iso_of_bijective_order_reflecting)
