import AFTD.Prelude
import AFTD.Kb.Tcs.LuTernaryMultiplier
import AFTD.Kb.Tcs.LuGirthReflectedPowers
import AFTD.Kb.Tcs.LuGirthNormOneDivisors
import AFTD.Kb.Tcs.LuMixedPowerWord
import AFTD.Kb.Tcs.LuGirthMixedPrimePowers
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuGirthSmoothParts
import AFTD.Kb.Tcs.LuWeightedWord

/-!
# lu_girth_ternary_lengths

Topic: graphs   Node: a0eefa34d3dc

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Experiments 65166, 65167, 65173, 65181. Compare the root-of-unity construction in lu_girth_smooth_parts.

In odd characteristic p different from three and field order greater than seven, any odd palindromic pure seed length m gives exact girth 4 m 3^j p^r at both predicted dimensions. The singleton is always such a seed. Apply lu_ternary_multiplier, LUTorus.repeat_valid, LUWalk.replicate_info and LUTorus.graph_of_valid. See the end of lu_girth_reflected_powers.
-/

open LUSplice in
theorem lu_girth_ternary_lengths (F : Type) [Field F] [Finite F] (p : ℕ) [Fact p.Prime]
    [CharP F p] (hp : p≠2) (hp3 : p≠3) (hq : 7 < Nat.card F) (m j r k : ℕ)
    (ho : Odd m) (hs : Symmetric F m) (hk : 2≤k)
    (hkn : k+4=4*m*3^j*p^r ∨ k+5=4*m*3^j*p^r) :
    (lazebnik_ustimenko_lambda_graph F k).girth = 4*m*3^j*p^r := by
  have h2 : (2:F) ≠ 0 := by
    have hh : ¬ p ∣ 2 := fun h₀ => by
      have := Nat.le_of_dvd (by decide) h₀
      have := (Fact.out : p.Prime).two_le
      omega
    simpa using mt (CharP.cast_eq_zero_iff F p 2).mp hh
  have h3 : (3:F) ≠ 0 := by
    have hh : ¬ p ∣ 3 := fun h₀ => by
      rcases (Nat.dvd_prime Nat.prime_three).mp h₀ with h1 | h3
      · have := (Fact.out : p.Prime).two_le; omega
      · exact hp3 h3
    simpa using mt (CharP.cast_eq_zero_iff F p 3).mp hh
  obtain ⟨w, hw, hv⟩ := lu_ternary_multiplier h2 h3 hq ho hs j
  have hh : 4*m*3^j*p^r = 2*(List.replicate (p^r) w).flatten.length := by
    rw [(LUWalk.replicate_info w hv.1 _).1, hw]; ring
  rw [hh] at hkn ⊢
  exact LUTorus.graph_of_valid _ (LUTorus.repeat_valid w hv p r) k hk hkn
