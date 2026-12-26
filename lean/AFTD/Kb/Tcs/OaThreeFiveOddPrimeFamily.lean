import AFTD.Prelude
import AFTD.Kb.Tcs.HasIndexOneOa
import AFTD.Kb.Tcs.OaThreeFiveProjectionFamily
import AFTD.Kb.Tcs.HasIndexOneOaThreeFiveFourDvd

/-!
# oa_three_five_odd_prime_family

Topic: combinatorics   Node: 54e95df75d96

Provenance: original. Related work: OP-4505. Compare arXiv:2612.40199, Theorems 1.1–1.5 and Construction 3.3, and the earlier ternary family oa_three_five_ternary_family. Order 350 lies outside the listed families. See experiments 79328, 79353 and 79484.

For any primes p and q and natural numbers a and b such that p is congruent to three modulo four, p^a is at least five and q^b is at least five, an index-one orthogonal array of strength three, degree five and order p^a times (p times q^b plus one) exists.
-/

theorem oa_three_five_odd_prime_family (p a q b : ℕ) (hp : Nat.Prime p) (hp4 : p % 4 = 3)
    (hq : Nat.Prime q) (hh : 5 ≤ p^a) (hg : 5 ≤ q^b) :
    has_index_one_oa 3 5 (p^a * (p * q^b + 1)) := by
  exact oa_three_five_projection_family p a q b hp (by omega) hq hh hg
    (has_index_one_oa_three_five_four_dvd (by omega) (by omega))
