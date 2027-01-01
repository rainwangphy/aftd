import AFTD.Prelude
import AFTD.Kb.Tcs.SimplicialBoundary

/-!
# interval_order_cohen_macaulay

Topic: combinatorics   Node: 48049e66aeaf

Provenance: formalization of a published result. Source: arXiv:2612.45590, Section 2 after Theorem 2.1. Use augmented simplicial chains on open interval order complexes. Grading precludes simplices above the top dimension.

For a finite partial order L with Fintype and GradeOrder ℕ L, a field K and an injective labeling o : L ↪ ℕ, define bd on functions Finset L → K by simplicial_boundary with classical decidable equality and the auxiliary linear order LinearOrder.lift' o o.injective. The predicate interval_order_cohen_macaulay K o requires the following for every x < y in the partial order and every natural k satisfying grade ℕ x + k + 1 < grade ℕ y. Call c : Finset L → K supported in size j when every S with c S ≠ 0 has cardinality j, consists of elements strictly between x and y and is a chain under the partial order. Every c supported in size k with bd c equal to the zero function admits b : Finset L → K supported in size k+1 with bd b = c. This includes size zero, corresponding to reduced degree minus one.
-/

/-- Vanishing below the top degree of reduced interval homology, using cardinality k for degree k minus one. The independent linear order orients simplices. -/
noncomputable def interval_order_cohen_macaulay {L : Type*} [Fintype L] [PartialOrder L]
    [GradeOrder ℕ L] (K : Type*) [Field K] (o : L ↪ ℕ) : Prop :=
  let bd : (Finset L → K) → Finset L → K := @simplicial_boundary L _ (Classical.typeDecidableEq L) (LinearOrder.lift' o o.injective) K _
  ∀ x y : L, x < y → ∀ k : ℕ, grade ℕ x + k + 1 < grade ℕ y →
    let chains := fun (j : ℕ) (c : Finset L → K) =>
      ∀ S, c S ≠ 0 → S.card = j ∧ (∀ z ∈ S, x < z ∧ z < y) ∧ IsChain (· ≤ ·) (S : Set L)
    ∀ c : Finset L → K, chains k c → bd c = 0 →
      ∃ b : Finset L → K, chains (k + 1) b ∧ bd b = c
