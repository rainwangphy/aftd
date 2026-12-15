import AFTD.Prelude

/-!
# forest_edge_polynomial

Topic: combinatorics   Node: 5096f90efa26

Provenance: formalization of a published result. Source: Helper for the obstruction in OP-3677, arXiv:2612.21051, Sections 5, 6 and 8. Use the coefficient order from the definition preceding Lemma 6.1.

For real a,b,c,d, forest_edge_polynomial a b c d is axy+bx+cy+d in the variables indexed by 0 and 1.
-/

open Finset Matrix Filter Topology
open scoped ComplexOrder Matrix
set_option maxHeartbeats 4800000
set_option maxRecDepth 4000

noncomputable def forest_edge_polynomial (a b c d : ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C a * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.C b * MvPolynomial.X 0 +
    MvPolynomial.C c * MvPolynomial.X 1 + MvPolynomial.C d
