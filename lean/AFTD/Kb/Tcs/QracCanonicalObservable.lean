import AFTD.Prelude
import AFTD.Kb.Tcs.QracCanonicalProjector

/-!
# qrac_canonical_observable

Topic: quantum   Node: f0fab8255d11

Provenance: formalization of a published result. Source: arXiv:2612.05055, Section 2.3.3, Eq. (25) and (27); written on the ambient space C^{2^n}

With n : ℕ and i : Fin n, in this order, returns the complex matrix indexed by Fin n → Bool on both sides equal to c • (P * D * P), where P = qrac_canonical_projector n, D = Matrix.diagonal (fun x : Fin n → Bool => if x i then (-1 : ℂ) else 1), and c is the real number 1 / Real.sqrt (1 - 1/n) (n cast to ℝ) cast to ℂ. This is β⋆^{-1} P_0 D_i P_0 with β⋆ = √(1 − 1/n), written as a matrix on the full space of dimension 2^n.
-/

noncomputable def qrac_canonical_observable (n : ℕ) (i : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := ((1 / Real.sqrt (1 - 1/(n:ℝ)) : ℝ) : ℂ) • (qrac_canonical_projector n * Matrix.diagonal (fun x : Fin n → Bool => if x i then (-1:ℂ) else 1) * qrac_canonical_projector n)
