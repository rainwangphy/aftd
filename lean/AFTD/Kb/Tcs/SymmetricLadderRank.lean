import AFTD.Prelude
import AFTD.Kb.Tcs.HasSymmetricLadder

/-!
# symmetric_ladder_rank

Topic: learning   Node: e423f343a5b2

Provenance: formalization of a published result. Source: arXiv:2612.17912 Definition 2.8(2)

The symmetric ladder rank ℓ₀(B) of a subset B ⊆ V in a bipartite graph with edge relation E is the supremum in ℕ∞ of all natural numbers n such that B contains the leaves of a symmetric n-ladder.
-/

/-- The symmetric ladder rank ℓ₀(B) of a set B ⊆ V, defined as the supremum in ℕ∞ of the lengths of all symmetric ladders with leaves in B. -/
noncomputable def symmetric_ladder_rank {U V : Type*} (E : U → V → Prop) (B : Set V) : ℕ∞ := ⨆ (n : ℕ) (_ : has_symmetric_ladder E B n), (n : ℕ∞)
