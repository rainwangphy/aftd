import AFTD.Prelude
import AFTD.Kb.Tcs.SternHankelPairWeight

/-!
# stern_hankel_pair_weight_sum_four

Topic: combinatorics   Node: 77dc3db485e2

Provenance: helper lemma. arXiv:2612.26228 §5.1

The sum of the weights w(a, b) over all pairs of residues a, b in {0, 1, 2, 3} modulo 4 is equal to 16.
-/

/-- The sum of the weights w(a,b) over all 16 residue pairs modulo 4 is 16. -/
theorem stern_hankel_pair_weight_sum_four :
    (∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range 4, sternHankelPairWeight a b) = 16 := rfl
