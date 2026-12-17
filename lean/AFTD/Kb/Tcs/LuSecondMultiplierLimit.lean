import AFTD.Prelude
import AFTD.Kb.Tcs.LuTwoScaleGirthLimit
import AFTD.Kb.Tcs.LuFixedFieldGirthLimit
import AFTD.Kb.Tcs.LuReflectedMultiplier
import AFTD.Kb.Tcs.LuGirthNormOneDivisors
import AFTD.Kb.Tcs.LuMixedPowerWord
import AFTD.Kb.Tcs.LuGirthSmoothParts
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph

/-!
# lu_second_multiplier_limit

Topic: graphs   Node: 27f48643856b

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Finite runs for lu_two_scale_girth_limit and the remaining field of order five. Experiments 65117, 65120, 65123.

A multiplier c with some prime divisor other than the characteristic p suffices to show girth divided by k tends to one. Write c=b p^e with b prime to p and b>1. Use lu_two_scale_girth_limit with seed p^(e*h) for a run of height h. LUGap.growAll in lu_fixed_field_girth_limit gives palindromes at c^i, then use LUTorus.repeat_valid with exponent e*(h−i).
-/

open Filter LUFold in
theorem lu_second_multiplier_limit (F : Type) [Field F] [Finite F]
    (p b c e : ℕ) [Fact p.Prime] [CharP F p] (hb : 1< b) (hc : ¬p ∣ b)
    (h : c=b*p^e) (mul : Multiplier F c) :
    Tendsto (fun k : ℕ => ((lazebnik_ustimenko_lambda_graph F k).girth:ℝ)/k)
      atTop (nhds 1) := by
  have hp_pos : 0 < p := Nat.Prime.pos Fact.out
  have hb_pos : 0 < b := by omega
  have hc_pos : 0 < c := by
    subst h
    positivity
  apply lu_two_scale_girth_limit F p b hb hc
  intro h_height
  refine ⟨p ^ (e * h_height), ?_, ?_⟩
  · positivity
  · intro i hi
    obtain ⟨v, hv_len, -, hv_val⟩ := LUGap.growAll hc_pos mul i
    refine ⟨(List.replicate (p ^ (e * (h_height - i))) v).flatten, ?_, ?_⟩
    · simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
      rw [hv_len, h]
      rw [mul_pow, ← pow_mul, mul_comm (b ^ i), ← mul_assoc, ← pow_add, ← mul_add,
        Nat.sub_add_cancel hi]
    · exact LUTorus.repeat_valid v hv_val p (e * (h_height - i))
