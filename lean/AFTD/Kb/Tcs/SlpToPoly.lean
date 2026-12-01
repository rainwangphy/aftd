import AFTD.Prelude
import AFTD.Kb.Tcs.ArithGate

/-!
# slp_to_poly

Topic: algorithms   Node: 5e0c351e1e6b

Provenance: original. Related work: arXiv:2611.02154, Section 2.2

The formal multivariate polynomial in MvPolynomial ι R computed by a straight-line program (list of arithmetic gates) over a commutative semiring R.
-/

/-- The formal multivariate polynomial computed by a division-free arithmetic straight-line program. -/
noncomputable def slp_to_poly {ι R : Type*} [CommSemiring R]
    (gates : List (ArithGate ι R)) : MvPolynomial ι R :=
  let eval_gate (prev : List (MvPolynomial ι R)) : ArithGate ι R → MvPolynomial ι R
    | .var i => MvPolynomial.X i
    | .const c => MvPolynomial.C c
    | .add j1 j2 => prev.getD j1 0 + prev.getD j2 0
    | .mul j1 j2 => prev.getD j1 0 * prev.getD j2 0
  let vals := gates.foldl (fun (acc : List (MvPolynomial ι R)) g => acc ++ [eval_gate acc g]) []
  vals.getLastD 0
