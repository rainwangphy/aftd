import AFTD.Prelude

/-!
# is_r_gather

Topic: approximation   Node: 73bdde3f3312

Provenance: formalization of a published result. Source: arXiv:2611.30875 Definition 1

For an arbitrary type V, a natural number r, and a collection of subsets S : Set (Set V), is_r_gather r S asserts that S is a partition of V (Setoid.IsPartition S) and every cluster C in S has natural-number cardinality at least r (r ≤ C.ncard).
-/

/-- An r-gather is a partition of V into clusters each of size at least r. -/
def is_r_gather {V : Type*} (r : ℕ) (S : Set (Set V)) : Prop := Setoid.IsPartition S ∧ ∀ C ∈ S, r ≤ C.ncard
