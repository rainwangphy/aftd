import AFTD.Prelude

/-!
# odd_prime_slot_conclusion

Topic: graphs   Node: 994b6a15e4ff

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. An exact comparison on short intervals of odd cofactors.

For positive real d,S and nonnegative W, if (dS)² ≤ W(d(S+S²)+(1+S)²) then dS < (W+1)(1+S).
-/

theorem odd_prime_slot_conclusion {d W S : ℝ} (dp : 0 < d) (_wp : 0 ≤ W) (sp : 0 < S)
    (cs : (d*S)^2 ≤ W*(d*(S+S^2)+(1+S)^2)) : d*S < (W+1)*(1+S) := by
  by_contra! h
  have bound : W*(1+S) ≤ d*S-(1+S) := by linarith only [h]
  have pos : 0 ≤ d*S+(1+S) := add_nonneg (mul_pos dp sp).le (by positivity)
  have cost := mul_le_mul_of_nonneg_right bound pos
  have full : W*(d*(S+S^2)+(1+S)^2) = W*(1+S)*(d*S+(1+S)) := by ring
  linarith only [cs,cost,full,show 0 < (1+S)^2 by positivity]
