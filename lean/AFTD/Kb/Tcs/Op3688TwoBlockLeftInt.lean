import AFTD.Prelude

/-!
# op_3688_twoBlockLeftInt

Topic: combinatorics   Node: 6a17f6534a62

Provenance: helper lemma. step towards op_3688_asymptotic_slicing_ratio_below_four_fifths

Integer two-block coverage condition for edges inside the a-block: for every sign pattern of the b-block (as booleans η) and every integer partial sum s = 2k − (a−1) with 0 ≤ k ≤ a−1, some plane j has |α·s + Σ_k U_{j,k} η_k − λ| < |α|.
-/

/-- Integer-valued two-block coverage condition for the a-block edges (stated via squares to stay in ℤ). -/
def op_3688_twoBlockLeftInt (a b r : ℕ) (α lam : ℤ) (U : Fin r → Fin b → ℤ) : Prop := ∀ (k : Fin a) (η : Fin b → Bool), ∃ j : Fin r,
  (α * (2 * (k : ℤ) - ((a - 1 : ℕ) : ℤ))
    + (∑ i : Fin b, U j i * (if η i then (1 : ℤ) else -1)) - lam) ^ 2 < α ^ 2
