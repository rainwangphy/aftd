import AFTD.Prelude
import AFTD.Kb.Tcs.DisjointBlockTransversalPCandidate

/-!
# disjoint_block_transversal_p_s

Topic: combinatorics   Node: 2a42ad34dc72

Provenance: formalization of a published result. Source: OP-3734

For any natural number s, disjoint_block_transversal_p_s s is the infimum in ℝ of disjoint_block_transversal_p_candidate s j over all natural numbers j in Finset.Icc 2 s, defined as sInf (disjoint_block_transversal_p_candidate s '' (Finset.Icc 2 s : Set ℕ)).
-/

/-- The sharp Bernoulli coverage rate p_s defined as the infimum of candidate rates over j ∈ [2, s]. -/
noncomputable def disjoint_block_transversal_p_s (s : ℕ) : ℝ := sInf (disjoint_block_transversal_p_candidate s '' (Finset.Icc 2 s : Set ℕ))
