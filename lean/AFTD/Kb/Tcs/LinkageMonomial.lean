import AFTD.Prelude

/-!
# linkage_monomial

Topic: algorithms   Node: c31ce575b580

Provenance: original. Related work: arXiv:2611.02154, Section 3

Given a family of vertex paths P : Fin k → List V in a graph on vertex type V with decidable equality, linkage_monomial P is the monomial in MvPolynomial (V × V) (ZMod 2) defined as the product over all i : Fin k of the product of edge variables MvPolynomial.X (u, v) for all consecutive pairs (u, v) in the list (P i).zip (P i).tail.
-/

/-- The monomial corresponding to an ordered tuple of paths, given by the product of edge variables. -/
noncomputable def linkage_monomial {V : Type*} [DecidableEq V] {k : ℕ}
    (P : Fin k → List V) : MvPolynomial (V × V) (ZMod 2) := ∏ i : Fin k, ((P i).zip (P i).tail |>.map MvPolynomial.X).prod
