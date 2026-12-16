import AFTD.Prelude

/-!
# op_3688_twoBlockRightInt

Topic: combinatorics   Node: fbc21ed3ad2a

Provenance: helper lemma. step towards op_3688_asymptotic_slicing_ratio_below_four_fifths

Integer two-block coverage condition for edges inside the b-block: for every integer sum s = 2k − a with 0 ≤ k ≤ a, every coordinate k₀ of the b-block and every sign pattern η of the b-block, some plane j has |α·s + Σ_{i≠k₀} U_{j,i} η_i − λ| < |U_{j,k₀}|.
-/

/-- Integer-valued two-block coverage condition for the b-block edges (squares, to stay in ℤ). -/
def op_3688_twoBlockRightInt (a b r : ℕ) (α lam : ℤ) (U : Fin r → Fin b → ℤ) : Prop := ∀ (k : Fin (a + 1)) (k₀ : Fin b) (η : Fin b → Bool), ∃ j : Fin r,
  (α * (2 * (k : ℤ) - (a : ℤ))
    + (∑ i : Fin b, if i = k₀ then 0 else U j i * (if η i then (1 : ℤ) else -1)) - lam) ^ 2
    < (U j k₀) ^ 2
