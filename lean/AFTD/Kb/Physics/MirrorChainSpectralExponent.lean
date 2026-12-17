import AFTD.Prelude

/-!
# mirror_chain_spectral_exponent

Topic: classical_mechanics   Node: 8f3c4a08a9f7

Provenance: formalization of a published result. Source: OP-3852

mirror_chain_spectral_exponent takes a natural number p, a proof hp : 0 < p, a function d : Fin p → ℝ, a family of complex polynomials Φ : Fin p → Polynomial ℂ, and an index r : Fin (p + 1), and returns the real number s_r = (2/π) arcsin(Im(exp(-πiμ) * (Φ r)(0))) if r.val < p, and (2/π) arcsin(Im(exp(-πiμ) * (Φ 0)(0))) if r.val = p, where μ = (1/p) ∑_{a : Fin p} d a is the mean of d.
-/

/-- The Szego power exponents s_r from circle orthogonal polynomials at zero, with s_p = s_0. -/
noncomputable def mirror_chain_spectral_exponent (p : ℕ) (hp : 0 < p) (d : Fin p → ℝ)
    (Φ : Fin p → Polynomial ℂ) (r : Fin (p + 1)) : ℝ :=
  let μ : ℝ := (∑ a : Fin p, d a) / (p : ℝ)
  let s_val : ℂ → ℝ := fun z => (2 / Real.pi) * Real.arcsin (Complex.exp (- (Real.pi : ℂ) * Complex.I * (μ : ℂ)) * z).im
  if h : r.val < p then
    s_val ((Φ ⟨r.val, h⟩).eval 0)
  else
    s_val ((Φ ⟨0, hp⟩).eval 0)
