import AFTD.Prelude
import AFTD.Kb.Tcs.NatSelfDelimitingCode
import AFTD.Kb.Tcs.RatSelfDelimitingCode

/-!
# ks2_signed_fraction_code

Topic: np_completeness   Node: b3eb8aa8ce0b

Provenance: helper lemma. Explicit dyadic phase transformation for the distinct-vector question, arXiv:2611.27740, Section 4. Exact binary coding and polynomial-time TM2 implementation.

For positive coprime natural numbers a and b, the binary encoding of their signed quotient consists of the chosen sign bit followed by the self-delimiting natural-number encodings of a and b.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator

theorem ks2_signed_fraction_code (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : Nat.Coprime a b) (s : Bool) :
    rat_self_delimiting_code ((if s then (-1:ℚ) else 1) * ((a:ℚ)/(b:ℚ))) =
      [s] ++ nat_self_delimiting_code a ++ nat_self_delimiting_code b := by
  have hh := Rat.num_div_eq_of_coprime (a := (a:ℤ)) (b := (b:ℤ)) (by exact_mod_cast hb)
    (by simpa using hc)
  have hd := Rat.den_div_eq_of_coprime (a := (a:ℤ)) (b := (b:ℤ)) (by exact_mod_cast hb)
    (by simpa using hc)
  have hn : ((a:ℚ)/(b:ℚ)).num = (a:ℤ) := by simpa using hh
  have hden : ((a:ℚ)/(b:ℚ)).den = b := by
    apply Int.ofNat_inj.mp
    simpa only [Int.cast_natCast,Int.natAbs_natCast] using hd
  have hp : 0 < (a:ℚ)/(b:ℚ) := by positivity
  cases s <;> simp [rat_self_delimiting_code, hn, hden, hp, hp.not_gt, Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den]
