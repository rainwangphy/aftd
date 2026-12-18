import AFTD.Prelude

/-!
# is_complex_projective_moment_design

Topic: combinatorics   Node: 99b070bc4f63

Provenance: original. Related work: AFTD follow-up to OP-3583. Khandhawit arXiv:2612.17520 §4.4 and Scott arXiv:quant-ph/0604049 Eq. (4) motivate the phase-averaged extension to complex lines.

For natural d,N,q and N indexed complex d-vectors vᵢ, require that each has norm one, that ‖⟨vᵢ,vⱼ⟩ℂ‖<1 whenever i≠j, and that for every natural k from 1 to q inclusive and every unit complex d-vector u, ∑ᵢ ‖⟨u,vᵢ⟩ℂ‖^(2k) = N/binomial(d+k−1,k) in ℝ, with natural subtraction in the binomial and total division.
-/

def is_complex_projective_moment_design {d N : ℕ} (q : ℕ)
    (v : Fin N → EuclideanSpace ℂ (Fin d)) : Prop :=
  (∀ i, ‖v i‖ = 1) ∧ (∀ i j, i ≠ j → ‖inner ℂ (v i) (v j)‖ < 1) ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ q → ∀ u : EuclideanSpace ℂ (Fin d), ‖u‖ = 1 →
      (∑ i, ‖inner ℂ u (v i)‖^(2*k)) = (N:ℝ) / (Nat.choose (d+k-1) k : ℝ)
