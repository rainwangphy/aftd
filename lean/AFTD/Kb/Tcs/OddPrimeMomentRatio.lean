import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeMomentGap

/-!
# odd_prime_moment_ratio

Topic: graphs   Node: d8cc285eccf9

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

Let 2 ≤ u < v be integers, k,j nonnegative integers and L=k+j > 0. Let t count the positive counts. If 2L+1 ≤ R and uk²+vj²+t+L² ≤ (R+1)L, then Luv(u+v+2) < R(u+v)(u+v−1).
-/

theorem odd_prime_moment_ratio {u v k j R : ℕ} (hu : 2 ≤ u) (hv : u < v)
    (hl : 0 < k+j) (spacing : 2*(k+j)+1 ≤ R)
    (moment : u*k^2 + v*j^2 + (if k=0 then 0 else 1) + (if j=0 then 0 else 1) +
      (k+j)^2 ≤ (R+1)*(k+j)) :
    (k+j)*u*v*(u+v+2) < R*(u+v)*(u+v-1) := by
  by_cases short : u+v = 5 ∧ k+j < 10
  · rw [show u=2 by omega,show v=3 by omega]
    norm_num
    omega
  let t : ℕ := (if k=0 then 0 else 1) + (if j=0 then 0 else 1)
  have nat : u*k^2 + v*j^2 + t + (k+j)^2 ≤ (R+1)*(k+j) := by
    dsimp only [t]
    rw [← add_assoc (u*k^2 + v*j^2)]
    exact moment
  have m : (u:ℝ)*(k:ℝ)^2 + (v:ℝ)*(j:ℝ)^2 + t + ((k:ℝ)+j)^2 ≤
      ((R:ℝ)+1)*((k:ℝ)+j) := by exact_mod_cast nat
  have p : 3*(u:ℝ)*v*((k:ℝ)+j)^2 <
      ((u:ℝ)+v-1)*(((u:ℝ)*k-(v:ℝ)*j)^2 + ((u:ℝ)+v)*(((k:ℝ)+j)^2-((k:ℝ)+j)+t)) :=
    odd_prime_moment_gap hu hv hl (fun h => by omega)
  have sp : 0 ≤ ((u:ℝ)+v-1)*((u:ℝ)+v) := by
    have h : (1:ℝ) ≤ (u:ℝ)+v := by exact_mod_cast (show 1 ≤ u+v by omega)
    exact mul_nonneg (sub_nonneg.mpr h) (by positivity)
  have lp : 0 < (k:ℝ)+j := by exact_mod_cast hl
  rw [← Nat.cast_lt (α:=ℝ)]
  push_cast [Nat.cast_sub (show 1 ≤ u+v by omega)]
  apply (mul_lt_mul_iff_left₀ lp).mp
  linarith only [p,mul_le_mul_of_nonneg_left m sp]
