import AFTD.Prelude

/-!
# is_bonsai_transform_signature

Topic: combinatorics   Node: 15a470f3a21e

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 and the hook formulation of Corollary 7.7. Used for reconstruction under repeated forest grafting with a fixed background.

Conditions on P(x,z) of order d and a proposition indicating an edge. The x degree is d, the values at x=0,1 are 1 and (1+z)^d. At z=0,−1 the specializations are 1 and a nonnegative integer power of 1−x. The leading z coefficient is x^d. The ratio of the next to leading x coefficient to the leading x coefficient has the form i/z+j/(1+z) with natural i≤d and j, and i<d if there is an edge. The equation for this ratio is cross multiplied.
-/

def is_bonsai_transform_signature (P : Polynomial (Polynomial ℝ)) (d : ℕ) (edge : Prop) : Prop :=
  P.natDegree = d ∧ P.eval 0 = 1 ∧ P.eval 1 = (1+Polynomial.X)^d ∧
  P.map (Polynomial.evalRingHom (0:ℝ)) = 1 ∧
  (∃ r : ℕ, P.map (Polynomial.evalRingHom (-1:ℝ)) = (1-Polynomial.X)^r) ∧
  (Polynomial.Bivariate.swap P).leadingCoeff = Polynomial.X^d ∧
  ∃ i j : ℕ, i ≤ d ∧ (edge → i < d) ∧
    (Polynomial.X * (1+Polynomial.X)) * P.nextCoeff =
    ((i:Polynomial ℝ) * (1+Polynomial.X) + (j:Polynomial ℝ) * (Polynomial.X : Polynomial ℝ)) * P.leadingCoeff
