import AFTD.Prelude

/-!
# ccz_flower_p1_branch_zero

Topic: quantum_mechanics   Node: 31c7b712dbb1

Provenance: helper lemma. step towards op_2949_ccz_flower_perfect_negativity_limit

The branch of the perfect (p = 1) CCZ flower amplitude over central bit 0: the constant vector with value 2^(-(m+1/2)) on every petal configuration.
-/

/-- The central-bit-0 branch of the perfect CCZ flower amplitude: the constant vector of norm 2^(-1/2). -/
noncomputable def ccz_flower_p1_branch_zero (m : ℕ) : (Fin m → Fin 2 × Fin 2) → ℝ := fun _ => (1 / Real.sqrt 2) * (1 / 2 : ℝ) ^ m
