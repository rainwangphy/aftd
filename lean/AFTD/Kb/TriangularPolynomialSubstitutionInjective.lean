import AFTD.Prelude
import AFTD.Kb.PositiveDegreeCompInjective

/-!
# triangular_polynomial_substitution_injective

Topic: algebra   Node: 801b2ccf16f2

Provenance: helper lemma. Polynomial substitution for uniform-group suffixes related to arXiv:2612.02091v1, Conjecture 4.4.

Applying an injective coefficient-ring endomorphism and then composing with a positive-degree polynomial is injective.
-/

open Polynomial in
theorem triangular_polynomial_substitution_injective {R : Type*} [CommRing R] [IsDomain R]
    (f : R →+* R) (hf : Function.Injective f) (q : R[X]) (hq : 0 < q.natDegree) :
    Function.Injective (fun p : R[X] => (p.map f).comp q) := by
  exact (positive_degree_comp_injective q hq).comp (Polynomial.map_injective f hf)
