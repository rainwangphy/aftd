import AFTD.Prelude
import AFTD.Kb.Tcs.IsCapsule

/-!
# is_capsule_trade

Topic: combinatorics   Node: a3c1fdc4a09d

Provenance: formalization of a published result. Source: arXiv:2612.33404, Definition 3

In the binary hypercube with vertices `Fin n → ZMod 2`, a capsule trade is a pair of nonempty disjoint finite collections X and Y of subsets of vertices such that every element of X and Y is a capsule (satisfies `is_capsule n`), the capsules in X are pairwise disjoint, the capsules in Y are pairwise disjoint, and the union of capsules in X equals the union of capsules in Y (`X.biUnion id = Y.biUnion id`).
-/

/-- A capsule trade in the binary hypercube is a pair of nonempty disjoint collections of capsules with pairwise disjoint elements whose unions coincide. -/
def is_capsule_trade (n : ℕ) (X Y : Finset (Finset (Fin n → ZMod 2))) : Prop :=
  X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧
  (∀ K ∈ X, is_capsule n K) ∧ (∀ K ∈ Y, is_capsule n K) ∧
  (∀ K1 ∈ X, ∀ K2 ∈ X, K1 ≠ K2 → Disjoint K1 K2) ∧
  (∀ K1 ∈ Y, ∀ K2 ∈ Y, K1 ≠ K2 → Disjoint K1 K2) ∧
  X.biUnion id = Y.biUnion id
