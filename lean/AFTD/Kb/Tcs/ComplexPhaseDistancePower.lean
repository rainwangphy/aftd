import AFTD.Prelude

/-!
# complex_phase_distance_power

Topic: combinatorics   Node: 8da08d4c059f

Provenance: original. Related work: AFTD follow-up to OP-3583. Khandhawit arXiv:2612.17520 §4.4 and Scott arXiv:quant-ph/0604049 Eq. (4) motivate the phase-averaged extension to complex lines.

For natural d,p, real R and complex d-vectors u,a, sum over k=0,...,floor(p/2) the terms binomial(p,2k) binomial(2k,k) (R²+‖a‖²)^(p−2k) (R ‖⟨u,a⟩ℂ‖)^(2k), as real numbers with natural exponents. For unit u this finite formula represents the uniform phase average of ‖Ru−exp(iθ)a‖^(2p).
-/

noncomputable def complex_phase_distance_power {d : ℕ} (p : ℕ) (R : ℝ)
    (u a : EuclideanSpace ℂ (Fin d)) : ℝ :=
  ∑ k ∈ Finset.range (p/2+1), (p.choose (2*k) : ℝ) * ((2*k).choose k : ℝ) *
    (R^2 + ‖a‖^2)^(p-2*k) * (R * ‖inner ℂ u a‖)^(2*k)
