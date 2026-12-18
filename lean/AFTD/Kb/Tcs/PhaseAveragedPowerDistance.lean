import AFTD.Prelude

/-!
# phase_averaged_power_distance

Topic: combinatorics   Node: 6069675cb368

Provenance: original. Related work: arXiv:2612.17520; arXiv:quant-ph/0604049; arXiv:1104.4692

The phase average of the 2p-th power of the distance between R*u and exp(i*theta)*a for complex d-vectors u and a, defined as the finite binomial sum over j from 0 to floor(p/2) of choose(p, 2j) * choose(2j, j) * (R^2 + ||a||^2)^(p - 2j) * R^(2j) * ||<u, a>||^(2j).
-/

/-- Phase average of the 2p-th power distance between Ru and exp(iθ)a. -/
noncomputable def phase_averaged_power_distance {d : ℕ} (p : ℕ) (R : ℝ)
    (u a : EuclideanSpace ℂ (Fin d)) : ℝ :=
  ∑ j ∈ Finset.range (p / 2 + 1),
    (Nat.choose p (2 * j) : ℝ) * (Nat.choose (2 * j) j : ℝ) *
      (R^2 + ‖a‖^2)^(p - 2 * j) * R^(2 * j) * ‖inner ℂ u a‖^(2 * j)
