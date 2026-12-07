import AFTD.Prelude
import AFTD.Kb.Tcs.DecisionTree

/-!
# DecisionTree.leafWeight

Topic: complexity_basics   Node: 6fb98a6bec6a

Provenance: formalization of a published result. Source: arXiv:2612.04325, equation (10)

The potential weight $W_B(T)$ of a decision tree $T$ with base $B$, equal to the sum over all leaves of $B$ raised to the depth of the leaf.
-/

/-- The leaf weight sum W_B(T) = ∑_{ℓ ∈ leaves(T)} B^{|ℓ|} of a decision tree with base B. -/
noncomputable def DecisionTree.leafWeight {n : ℕ} (B : ℝ) (T : DecisionTree n) : ℝ := match T with
  | .leaf _ => 1
  | .branch _ lo hi => B * (lo.leafWeight B + hi.leafWeight B)
