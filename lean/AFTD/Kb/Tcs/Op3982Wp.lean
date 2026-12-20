import AFTD.Prelude

/-!
# op_3982_wp

Topic: combinatorics   Node: 78edccc7d381

Provenance: helper lemma. step towards op_3982_multiple_sign_changes

Witness probability on Bool: p(true) = 29/76, p(false) = 47/76.
-/

/-- Witness letter law on Bool, rational probabilities with denominator 76. -/
noncomputable def op_3982_wp (b : Bool) : ℝ := if b then 29 / 76 else 47 / 76
