import AFTD.Prelude
import AFTD.Kb.Tcs.OseFiniteHilbertNegativeTypeWitness
import AFTD.Kb.Tcs.OseSquareSumProductOneStrongCoverLower
import AFTD.Kb.Tcs.IsOneStronglyEuclidean
import AFTD.Kb.Tcs.EmbedsIntoHilbertWithDistortion

/-!
# ose_non_euclidean_square_sum_product_cover

Topic: algorithms   Node: e51e400c9591

Provenance: original. Related work: OP-1304, arXiv:2611.08546; finite square-sum products and one-strong covers.

Let n,b,k be natural numbers with 0<n. For each i : Fin n choose a metric M i on Fin (b+2) such that EmbedsIntoHilbertWithDistortion (Fin (b+2)) 1 is false for that metric. Let X be any metric space in universe u and v a map from all words Fin n → Fin (b+2) to X. For every two words x,y assume dist_X(v(x),v(y))² is the sum over coordinates i of dist_(M i)(x(i),y(i))². For any indexed family U : Fin k → Set X, assume every U j is one-strongly Euclidean in X and every image v(x) belongs to some U j. Then (b+2)^n ≤ k*((b+1)^n−1), where subtraction is in the natural numbers.
-/

theorem ose_non_euclidean_square_sum_product_cover.{u} {X : Type u} [MetricSpace X]
    (n b k : ℕ) (hn : 0<n) (M : Fin n → MetricSpace (Fin (b+2)))
    (hbad : ∀ i, ¬@EmbedsIntoHilbertWithDistortion (Fin (b+2)) (M i) 1)
    (v : (Fin n → Fin (b+2)) → X)
    (hv : ∀ x y,dist (v x) (v y)^2=∑ i,(letI := M i; dist (x i) (y i)^2))
    (U : Fin k → Set X) (hU : ∀ i,IsOneStronglyEuclidean (U i))
    (hcov : ∀ x,∃ i,v x ∈ U i) : (b+2)^n ≤ k*((b+1)^n-1) := by
  let d (i : Fin n) (x y : Fin (b+2)) : ℝ := letI := M i; dist x y^2
  have h (i : Fin n) : ∃ c : Fin (b+2) → ℝ, (∑ a,c a)=0 ∧ 0<∑ a,∑ z,c a*c z*d i a z := by
    letI := M i
    exact ose_finite_hilbert_negative_type_witness (Fin (b+2)) (hbad i)
  choose c hz hc using h
  exact ose_square_sum_product_one_strong_cover_lower n b k hn d c hz hc v hv U hU hcov
