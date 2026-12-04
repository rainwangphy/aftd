import AFTD.Prelude

/-!
# ccz_flower_p1_branch_one

Topic: quantum_mechanics   Node: 77964d151a54

Provenance: helper lemma. step towards op_2949_ccz_flower_perfect_negativity_limit

The branch of the perfect (p = 1) CCZ flower amplitude over central bit 1: 2^(-(m+1/2)) times the product over petals of -1 exactly on the petals in state (1,1).
-/

/-- The central-bit-1 branch of the perfect CCZ flower amplitude, carrying the sign product over the petals. -/
noncomputable def ccz_flower_p1_branch_one (m : ℕ) : (Fin m → Fin 2 × Fin 2) → ℝ := fun P => ((1 / Real.sqrt 2) * (1 / 2 : ℝ) ^ m) *
    ∏ i : Fin m, (if P i = ((1 : Fin 2), (1 : Fin 2)) then (-1 : ℝ) else 1)
