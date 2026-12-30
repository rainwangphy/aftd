import AFTD.Prelude

/-!
# ef1_identical_fails

Topic: fair_division   Node: ced0adf1c83b

Provenance: helper lemma. step towards ef1_identical_valuations_four_agents

For a common valuation u and two bundles A, B, the bundle B strictly one-deletion dominates A: u A < u B, and for every item g of A ∪ B, erasing g lowers u A strictly below u (B.erase g). This is exactly the negation of the EF1 comparison of A against B.
-/

/-- The failure of the EF1 comparison between two bundles under a common arbitrary valuation. -/
def ef1_identical_fails {m : ℕ} (u : Finset (Fin m) → ℝ) (A B : Finset (Fin m)) : Prop := u A < u B ∧ ∀ g ∈ A ∪ B, u (A.erase g) < u (B.erase g)
