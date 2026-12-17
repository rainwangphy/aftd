import AFTD.Prelude
import AFTD.Kb.Tcs.BinaryRank4NineVector
import AFTD.Kb.Tcs.TwoPowEqSuccIff

/-!
# binary_rank4_nine_relations

Topic: combinatorics   Node: 4ef119fb9280

Provenance: helper lemma. scout/2612-26857-coherent-colorings-of-matroids.md:1356

The vectors of binary_rank4_nine_vector satisfy the linear relations over ZMod 2: vector 1 equals vector 0, vector 5 equals vector 0 + vector 3 + vector 4, vector 6 equals vector 0 + vector 2 + vector 4, vector 7 equals vector 0 + vector 2 + vector 3, and vector 8 equals vector 0 + vector 2 + vector 3 + vector 4.
-/

/-- Linear relations among the vectors of the 9-element binary matroid. -/
theorem binary_rank4_nine_relations :
    binary_rank4_nine_vector 1 = binary_rank4_nine_vector 0 ∧
    binary_rank4_nine_vector 5 = binary_rank4_nine_vector 0 + binary_rank4_nine_vector 3 + binary_rank4_nine_vector 4 ∧
    binary_rank4_nine_vector 6 = binary_rank4_nine_vector 0 + binary_rank4_nine_vector 2 + binary_rank4_nine_vector 4 ∧
    binary_rank4_nine_vector 7 = binary_rank4_nine_vector 0 + binary_rank4_nine_vector 2 + binary_rank4_nine_vector 3 ∧
    binary_rank4_nine_vector 8 = binary_rank4_nine_vector 0 + binary_rank4_nine_vector 2 + binary_rank4_nine_vector 3 + binary_rank4_nine_vector 4 := by first | exact two_pow_eq_succ_iff | (apply two_pow_eq_succ_iff <;> assumption) | (apply two_pow_eq_succ_iff <;> simp_all) | simpa using two_pow_eq_succ_iff | (simp only [binary_rank4_nine_vector] at *; first | exact two_pow_eq_succ_iff | (apply two_pow_eq_succ_iff <;> assumption) | (apply two_pow_eq_succ_iff <;> simp_all) | simpa using two_pow_eq_succ_iff)
