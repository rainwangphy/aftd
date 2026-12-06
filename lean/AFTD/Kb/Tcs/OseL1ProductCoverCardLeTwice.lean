import AFTD.Prelude
import AFTD.Kb.Tcs.OseL1ProductOneStrongCardLeTwo
import AFTD.Kb.Tcs.IsOneStronglyEuclidean

/-!
# ose_l1_product_cover_card_le_twice

Topic: algorithms   Node: cd488e290bd4

Provenance: helper lemma. Counting consequence for OP-1304 in full sum-metric products.

A cover by k one-strongly Euclidean subsets in the sum product of two nontrivial metric spaces bounds the extended cardinality of the entire product by twice k.
-/

theorem ose_l1_product_cover_card_le_twice {Y Z : Type*} [MetricSpace Y] [MetricSpace Z]
    [Nontrivial Y] [Nontrivial Z] (k : ℕ) (U : Fin k → Set (WithLp 1 (Y × Z)))
    (hcov : (⋃ i, U i) = Set.univ) (hU : ∀ i, IsOneStronglyEuclidean (U i)) :
    (Set.univ : Set (WithLp 1 (Y × Z))).encard ≤ 2 * (k : ℕ∞) := by
  rw [← hcov]
  calc
    _ ≤ ∑ i, (U i).encard := Set.encard_iUnion_le_of_fintype U
    _ ≤ ∑ _i : Fin k, (2 : ℕ∞) := Finset.sum_le_sum fun i _ =>
      ose_l1_product_one_strong_card_le_two _ (hU i)
    _ = _ := by simp [mul_comm]
