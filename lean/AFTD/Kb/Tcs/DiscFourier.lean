import AFTD.Prelude

/-!
# discFourier

Topic: combinatorics   Node: e324408a2709

Provenance: formalization of a published result. Source: arXiv:2612.12000 Section 1, eq. (1.4) and Appendix B

The real part of the normalized discrete Fourier transform of a real-valued function f on ZMod (2q+1), mapping each k : ZMod (2q+1) to (Real.sqrt (2 * q + 1))⁻¹ * (ZMod.dft (fun x ↦ (f x : ℂ)) k).re.
-/

/-- Real part of the discrete Fourier transform of a real function on ZMod (2q+1), normalized by (2q+1)^{-1/2}. -/
noncomputable def discFourier (q : ℕ) (f : ZMod (2 * q + 1) → ℝ) : ZMod (2 * q + 1) → ℝ := fun k ↦ (Real.sqrt (2 * q + 1))⁻¹ * (ZMod.dft (fun x ↦ (f x : ℂ)) k).re
