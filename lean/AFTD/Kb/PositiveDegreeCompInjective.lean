import AFTD.Prelude

/-!
# positive_degree_comp_injective

Topic: algebra   Node: f86c6c1ad71d

Provenance: helper lemma. Polynomial substitution for uniform-group suffixes related to arXiv:2612.02091v1, Conjecture 4.4.

Over an integral domain, composition of polynomials with a fixed positive-degree polynomial is injective.
-/

open Polynomial in
theorem positive_degree_comp_injective {R : Type*} [CommRing R] [IsDomain R]
    (q : R[X]) (hq : 0 < q.natDegree) : Function.Injective (fun p : R[X] => p.comp q) := by
  intro p r h
  have hz : (p-r).comp q = 0 := by simp only [Polynomial.sub_comp, h, sub_self]
  rcases Polynomial.comp_eq_zero_iff.mp hz with heq | ⟨_, hconst⟩
  · exact sub_eq_zero.mp heq
  · have heq := congrArg Polynomial.natDegree hconst
    simp only [Polynomial.natDegree_C] at heq
    omega
