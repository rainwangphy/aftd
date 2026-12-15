import AFTD.Prelude

/-!
# forest_gram_polynomial

Topic: combinatorics   Node: c2429ead8982

Provenance: original. Related work: Helper for the obstruction in OP-3677, arXiv:2612.21051, Sections 5, 6 and 8. Extend the partition determinant to a real matrix argument X via principal minors. For incidence T, substituting X=TᴴT gives the determinant of I+T(Wᴴ diag(z) W)Tᴴ by forest_block_determinant.

Given a complex m by 4 matrix W and a real 4 by 4 matrix X, forest_gram_polynomial W X is the real polynomial in m variables obtained by summing over all subsets s of the row indices, including the empty subset. The term is the real part of the principal minor on s of W X Wᴴ times the product of the variables in s.
-/

open Finset Matrix Filter Topology
open scoped ComplexOrder Matrix
set_option maxHeartbeats 4800000
set_option maxRecDepth 4000

noncomputable def forest_gram_polynomial {m : ℕ}
    (W : Matrix (Fin m) (Fin 4) ℂ) (X : Matrix (Fin 4) (Fin 4) ℝ) :
    MvPolynomial (Fin m) ℝ :=
  let G := W * X.map Complex.ofRealHom * Wᴴ
  ∑ s : Finset (Fin m), MvPolynomial.C
    ((G.submatrix (Subtype.val : s → Fin m) (Subtype.val : s → Fin m)).det.re) *
      ∏ i ∈ s, MvPolynomial.X i
