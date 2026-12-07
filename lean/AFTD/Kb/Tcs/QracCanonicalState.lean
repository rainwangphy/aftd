import AFTD.Prelude
import AFTD.Kb.Tcs.QracCanonicalProjector

/-!
# qrac_canonical_state

Topic: quantum   Node: 585f4e62304e

Provenance: formalization of a published result. Source: arXiv:2612.05055, Section 2.3.2, Eq. (20); written on the ambient space C^{2^n}

With n : ℕ and x : Fin n → Bool, in this order, returns the complex matrix indexed by Fin n → Bool on both sides whose entry at row y and column z is 2 * P y x * star (P z x), where P = qrac_canonical_projector n. This is the rank-one operator |ψ⟩⟨ψ| of the vector ψ = √2 P|x⟩ (√2 times column x of P), written as a matrix on the full space of dimension 2^n rather than on the code space.
-/

noncomputable def qrac_canonical_state (n : ℕ) (x : Fin n → Bool) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := fun y z => 2 * qrac_canonical_projector n y x * star (qrac_canonical_projector n z x)
