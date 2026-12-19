import AFTD.Prelude
import AFTD.Kb.Tcs.TwoColorPartition

/-!
# two_color_partition_sign

Topic: combinatorics   Node: cffeb8539750

Provenance: helper lemma. step towards two_color_signed_positivity_k_two_m_two

The sign of a two-color partition pi is (-1)^(e_b + e_g), where e_b and e_g count the blue and green even parts.
-/

open scoped Classical in
/-- The sign appearing in the definition of two_color_c_prime, packaged as a function. -/
def two_color_partition_sign (n : ℕ) (π : TwoColorPartition n) : ℤ := (-1) ^ ((Multiset.filter Even π.blue.parts).card + (Multiset.filter Even π.green.parts).card)
