import AFTD.Prelude
import AFTD.Kb.Tcs.RectPartitions
import AFTD.Kb.Tcs.PartitionSize
import AFTD.Kb.Tcs.PartitionMinGap

/-!
# staircaseMarkedPoly

Topic: combinatorics   Node: 3731fa14a078

Provenance: formalization of a published result. Source: arXiv:2612.01900 Eq (1.2)

For natural numbers k and L, the staircase-marked partition polynomial staircaseMarkedPoly k L : Polynomial (Polynomial ℤ) is the sum over λ ∈ rectPartitions k L of Polynomial.C ((1 + Polynomial.X) ^ (partitionMinGap k λ)) * Polynomial.X ^ (partitionSize λ).
-/

/-- The staircase-marked partition polynomial F_{k,L}(q; β) in indeterminates q and β. -/
noncomputable def staircaseMarkedPoly (k L : ℕ) : Polynomial (Polynomial ℤ) := ∑ lam ∈ rectPartitions k L, Polynomial.C ((1 + Polynomial.X) ^ (partitionMinGap k lam)) * Polynomial.X ^ (partitionSize lam)
