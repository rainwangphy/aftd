import AFTD.Prelude

/-!
# forest_real_stable

Topic: combinatorics   Node: 5d8ea4982396

Provenance: formalization of a published result. Source: arXiv:2612.21051, Section 5, definition of stability restricted to real coefficients, including the zero polynomial.

A real polynomial p in m variables is forest_real_stable if p is zero or its complex evaluation at each m-tuple with every imaginary part strictly positive is nonzero.
-/

open Finset Matrix Filter Topology
open scoped ComplexOrder Matrix
set_option maxHeartbeats 4800000
set_option maxRecDepth 4000

def forest_real_stable {m : ℕ} (p : MvPolynomial (Fin m) ℝ) : Prop :=
  p = 0 ∨ ∀ z : Fin m → ℂ, (∀ i, 0 < (z i).im) →
    MvPolynomial.eval₂ Complex.ofRealHom z p ≠ 0
