import AFTD.Prelude

/-!
# transmission_partial_sum_diff

Topic: graphs   Node: 99dfd27b9078

Provenance: formalization of a published result. Source: arXiv:2612.03860 Section 6

For a sequence t of n real numbers indexed by Fin n and a natural number k, the partial-sum difference D_k(t) is the sum of t(Fin.rev i) - t i over all indices i with i.val < k.
-/

/-- The partial-sum transmission difference D_k is the sum of the k largest minus the k smallest elements. -/
def transmission_partial_sum_diff (n : ℕ) (t : Fin n → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.filter (fun (i : Fin n) => i.val < k) Finset.univ, (t (Fin.rev i) - t i)
