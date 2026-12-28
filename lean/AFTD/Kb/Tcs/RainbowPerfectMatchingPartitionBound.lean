import AFTD.Prelude
import AFTD.Kb.Tcs.RainbowPartitionRepresentatives
import AFTD.Kb.Tcs.RainbowPartitionClosedBound
import AFTD.Kb.Tcs.RainbowPartitionJointLayers

/-!
# rainbow_perfect_matching_partition_bound

Topic: combinatorics   Node: 2bff60095640

Provenance: original. Related work: Proposed exact answer to Uriel Feige, arXiv:2610.06125, Question 21. Related extremal bounds for partition-free families in Kleitman and Frankl–Kupavskii, arXiv:1706.00215, Theorems 1 and 2.

Let m,n be natural numbers with m ≥ 2. Assume the sum of Nat.choose (m−1) j over the closed interval from (m−1)/3 + 1 to 2·((m−1)/3) + 1 inclusive is strictly less than n, using natural-number division throughout. Fix the ground set to the top finset of Fin m. Given any family P indexed by Fin n of Finpartition partitions of this whole ground set, there exist a Finpartition Q of that same top finset and an injective function f from the subtype of Q.parts to Fin n such that for every member b of this subtype the block b.val belongs to the parts of P (f b). Repetitions of input partitions are allowed.
-/

theorem rainbow_perfect_matching_partition_bound
    (m n : ℕ) (hm : 2 ≤ m)
    (h : (∑ j ∈ Finset.Icc ((m - 1) / 3 + 1) (2 * ((m - 1) / 3) + 1),
        Nat.choose (m - 1) j) < n)
    (P : Fin n → Finpartition (⊤ : Finset (Fin m))) :
    ∃ Q : Finpartition (⊤ : Finset (Fin m)),
      ∃ f : ↥Q.parts → Fin n, Function.Injective f ∧
        ∀ b : ↥Q.parts, b.val ∈ (P (f b)).parts := by
  obtain r|⟨H,good,sz,_⟩ := rainbow_partition_representatives P (⟨0,by omega⟩ : Fin m)
  · exact r
  have le := rainbow_partition_closed_bound hm H good
  rw [sz] at le
  change RainbowLayer.goal m < n at h
  omega
