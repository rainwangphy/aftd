import AFTD.Prelude
import AFTD.Kb.Tcs.QracCliffordGenerator

/-!
# qrac_canonical_projector

Topic: quantum   Node: f5e3f721f79c

Provenance: formalization of a published result. Source: arXiv:2612.05055, Section 2.3.1, Eq. (17) and (18)

With n : ℕ, returns the complex matrix indexed by Fin n → Bool on both sides equal to (1/2 : ℂ) • (1 + c • ∑ i : Fin n, qrac_clifford_generator n i), where 1 is the identity matrix and c is the real number 1 / Real.sqrt n (n cast to ℝ) cast to ℂ. This is P_0 = (I + J)/2 with J = n^{-1/2} ∑_i T_i.
-/

noncomputable def qrac_canonical_projector (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (1/2 : ℂ) • (1 + ((1 / Real.sqrt (n:ℝ) : ℝ) : ℂ) • ∑ i : Fin n, qrac_clifford_generator n i)
