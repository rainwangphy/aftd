import AFTD.Prelude

/-!
# cv_reference_size

Topic: quantum_mechanics   Node: 9465a2f6805f

Provenance: formalization of a published result. Source: arXiv:2612.01750

The leaf size B_j(d) = sum_{i=0}^j binom(d,i) of the order-j, depth-d reference bundle.
-/

/-- Sum of binomial coefficients B_j(d) = sum_{i=0}^j choose(d,i). -/
def cv_reference_size (j d : ℕ) : ℕ := open scoped BigOperators in ∑ i ∈ Finset.range (j + 1), Nat.choose d i
