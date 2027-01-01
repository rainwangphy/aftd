import AFTD.Prelude

/-!
# odd_prime_moment_gap

Topic: graphs   Node: 6d2bdc4ef693

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

For integers 2 ≤ u < v and nonnegative integer counts k,j with L=k+j positive, put s=u+v and let t count the nonzero counts. Assume L ≥ 10 if s=5. Then 3uvL² < (s−1)((uk−vj)² + s(L²−L+t)).
-/

theorem odd_prime_moment_gap {u v k j : ℕ} (hu : 2 ≤ u) (hv : u < v)
    (hl : 0 < k+j) (long : u+v = 5 → 10 ≤ k+j) :
    let s := (u:ℝ)+v
    let L := (k:ℝ)+j
    let t : ℕ := (if k=0 then 0 else 1) + (if j=0 then 0 else 1)
    3*(u:ℝ)*v*L^2 <
      (s-1)*(((u:ℝ)*k-(v:ℝ)*j)^2 + s*(L^2-L+t)) := by
  intro s L t
  let X := (u:ℝ)*k-(v:ℝ)*j
  have hs : 5 ≤ s := by
    dsimp only [s]
    exact_mod_cast (show 5 ≤ u+v by omega)
  have sp : 0 < s-1 := by linarith only [hs]
  have ss : 0 < (s-1)*s := mul_pos sp (by linarith only [hs])
  have lp : 0 < L := by dsimp only [L]; exact_mod_cast hl
  have quad : 4*(u:ℝ)*v < s^2 := by
    have lt : (u:ℝ) < v := by exact_mod_cast hv
    dsimp only [s]
    linarith only [sq_pos_of_pos (sub_pos.mpr lt)]
  change 3*(u:ℝ)*v*L^2 < (s-1)*(X^2 + s*(L^2-L+t))
  by_cases zero : k=0 ∨ j=0
  · have ht : t = 1 := by
      rcases zero with hz|hz
      · simp [t,hz,show j ≠ 0 by omega]
      · simp [t,hz,show k ≠ 0 by omega]
    have square : 4*L^2 ≤ X^2 := by
      rcases zero with hz|hz
      · have low : (2:ℝ) ≤ v := by exact_mod_cast (show 2 ≤ v by omega)
        have le := mul_le_mul_of_nonneg_right low (Nat.cast_nonneg j : (0:ℝ) ≤ j)
        simp only [X,L,hz,Nat.cast_zero,mul_zero,zero_add,zero_sub,neg_sq]
        linarith only [mul_self_le_mul_self (by positivity) le]
      · have low : (2:ℝ) ≤ u := by exact_mod_cast hu
        have le := mul_le_mul_of_nonneg_right low (Nat.cast_nonneg k : (0:ℝ) ≤ k)
        simp only [X,L,hz,Nat.cast_zero,mul_zero,add_zero,sub_zero]
        linarith only [mul_self_le_mul_self (by positivity) le]
    have a : 12*(u:ℝ)*v < (s-1)*(16+3*s) := by linarith only [quad,hs]
    have b : 3*L^2 ≤ 4*(L^2-L+1) := by linarith only [sq_nonneg (L-2)]
    rw [ht,Nat.cast_one]
    linarith only [mul_lt_mul_of_pos_right a (sq_pos_of_pos lp),
      mul_le_mul_of_nonneg_left b ss.le, mul_le_mul_of_nonneg_left square sp.le]
  have ht : t = 2 := by simp [t,(not_or.mp zero).1,(not_or.mp zero).2]
  rw [ht,Nat.cast_ofNat]
  have nn := mul_nonneg sp.le (sq_nonneg X)
  by_cases five : u+v = 5
  · have a : 30*(u:ℝ)*v = 9*(s-1)*s := by
      norm_num [s,show u=2 by omega,show v=3 by omega]
    have ten : 10 ≤ L := by dsimp only [L]; exact_mod_cast long five
    have b : 9*L^2 < 10*(L^2-L+2) := by
      linarith only [mul_nonneg lp.le (sub_nonneg.mpr ten)]
    linarith only [congrArg (fun z : ℝ => z*L^2) a,
      mul_lt_mul_of_pos_left b ss,nn]
  have a : 24*(u:ℝ)*v < 7*(s-1)*s := by
    by_cases six : u+v = 6
    · norm_num [s,show u=2 by omega,show v=4 by omega]
    have seven : 7 ≤ s := by
      dsimp only [s]
      exact_mod_cast (show 7 ≤ u+v by omega)
    linarith only [quad,mul_nonneg (show 0 ≤ s by linarith only [hs]) (sub_nonneg.mpr seven)]
  have b : 7*L^2 ≤ 8*(L^2-L+2) := by linarith only [sq_nonneg (L-4)]
  linarith only [mul_lt_mul_of_pos_right a (sq_pos_of_pos lp),
    mul_le_mul_of_nonneg_left b ss.le,nn]
