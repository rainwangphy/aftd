import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeFloorUnionEstimate

/-!
# odd_prime_long_cofactor_transfer

Topic: graphs   Node: 58d6aacb2031

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

Let c,u,v,m,L,n be natural with c positive and 2 ≤ u < v. If 0 ≤ x ≤ 1 and m+3u ≤ xn/c, then L+floor(m/(uv)) ≤ floor(m/u)+floor(m/v) implies L ≤ x(floor(n/(cu))+floor(n/(cv))−floor(n/(cuv))).
-/

theorem odd_prime_long_cofactor_transfer {n c u v m L : ℕ}
    (hc : 0 < c) (hu : 2 ≤ u) (hv : u < v)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (room : (m:ℝ)+3*u ≤ x*(n/(c:ℝ)))
    (hL : L + m/(u*v) ≤ m/u+m/v) :
    (L:ℝ) ≤ x * ↑(n/(c*u)+n/(c*v)-n/(c*u*v) : ℕ) := by
  let D := n/(c*u)+n/(c*v)-n/(c*u*v)
  let F := ((u:ℝ)+v-1)/(u*v)
  have up : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have vp : (0:ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have f : 1 ≤ (u:ℝ)*F := by
    unfold F
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact mul_le_mul_of_nonneg_left (by linarith [show (2:ℝ) ≤ u by exact_mod_cast hu]) up.le
  have pos : 0 ≤ F := nonneg_of_mul_nonneg_right (zero_le_one.trans f) up
  have lo : (n:ℝ)/c*F-2 ≤ D := (odd_prime_floor_union_estimate hc hu hv n).1
  have hi : (L:ℝ) ≤ (m:ℝ)*F+1 := by
    have h := (odd_prime_floor_union_estimate (show 0 < 1 by decide) hu hv m).2
    simp only [one_mul,Nat.cast_one,div_one] at h
    exact le_trans (Nat.cast_le.mpr (Nat.le_sub_of_add_le hL)) h
  linarith only [mul_le_mul_of_nonneg_right room pos,mul_le_mul_of_nonneg_left lo hx,
    hi,hx',f]
