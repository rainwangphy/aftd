import AFTD.Prelude
import AFTD.Kb.NumberTheory.TwoPrimeD

/-!
# twoPrimeC

Topic: elementary_number_theory   Node: 68975ff596e7

Provenance: formalization of a published result. Source: arXiv:2612.28014 Theorem 3.2

The two-prime gap polynomial C_{α,β} is defined as the polynomial D_{0,0} from the two-prime polynomial recurrence.
-/

/-- The two-prime gap polynomial C_{α,β} = D_{0,0} -/
noncomputable def twoPrimeC (p q α β : ℕ) : MvPolynomial (Fin α ⊕ Fin β) ℤ := twoPrimeD p q α β 0 0
