import AFTD.Prelude

/-!
# spring_chain_thermodynamic_dispersion

Topic: classical_mechanics   Node: ed316f9ad70b

Provenance: formalization of a published result. Source: knowledgebase, OP-3735

For a free path of n+1 masses m and n springs k, the thermodynamic dispersion F_n is (1/n) log(((mean m)^(n+1) (mean c)^n) / ((∏ mᵢ) (∏ cᵢ))), where cᵢ = 1/kᵢ, with natural logarithm and separate arithmetic means.
-/

/-- Thermodynamic dispersion F_n of a spring-mass chain with n+1 masses and n springs. -/
noncomputable def spring_chain_thermodynamic_dispersion (n : ℕ) (m : Fin (n + 1) → ℝ) (k : Fin n → ℝ) : ℝ := (1 / (n : ℝ)) * Real.log (
    (((∑ i : Fin (n + 1), m i) / ((n : ℝ) + 1)) ^ (n + 1) *
     ((∑ i : Fin n, (k i)⁻¹) / (n : ℝ)) ^ n) /
    ((∏ i : Fin (n + 1), m i) * ∏ i : Fin n, (k i)⁻¹)
  )
