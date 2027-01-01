import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeFloorDensity

/-!
# odd_prime_short_cofactor_transfer

Topic: graphs   Node: cb441995d160

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

Let n,c,u,v,M,R,L,H be natural, c,M positive, 2 ≤ u < v < H, cuv ≤ n and R ≤ M. Suppose R ≤ (1+1/(4MH²))xn/c for real x ≥ 0. If Luv(u+v+2) < R(u+v)(u+v−1), then L ≤ x(floor(n/(cu))+floor(n/(cv))−floor(n/(cuv))).
-/

theorem odd_prime_short_cofactor_transfer {n c u v M R L H : ℕ}
    (hc : 0 < c) (hu : 2 ≤ u) (hv : u < v) (big : c*u*v ≤ n)
    (hH : v < H) (hM : 1 ≤ M) (hr : R ≤ M)
    (x : ℝ) (hx : 0 ≤ x)
    (room : (R:ℝ) ≤ (1+1/((M:ℝ)*(2*H)*(2*H)))*(x*(n/(c:ℝ))))
    (hL : L*u*v*(u+v+2) < R*(u+v)*(u+v-1)) :
    (L:ℝ) ≤ x * ↑(n/(c*u)+n/(c*v)-n/(c*u*v) : ℕ) := by
  let D := n/(c*u)+n/(c*v)-n/(c*u*v)
  let s := (u+v)*(u+v-1)
  let t := u*v*(u+v+2)
  have tp : (0:ℝ) < t := by
    have vp : 0 < v := by omega
    have up : 0 < u := by omega
    unfold t
    positivity
  have cp : (0:ℝ) < c := by exact_mod_cast hc
  let Z := M*(2*H)*(2*H)
  have zp : (0:ℝ) < Z := by
    have hp : 0 < H := by omega
    have mp : 0 < M := by omega
    unfold Z
    positivity
  have lb : L*t+1 ≤ R*s := by
    simpa only [t,s,← Nat.mul_assoc] using (show L*u*v*(u+v+2)+1 ≤ R*(u+v)*(u+v-1) from hL)
  have ub : R*s ≤ Z := by
    unfold s Z
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul hr (by omega)) (by omega)
  have scaled : (1+1/(Z:ℝ))*((L:ℝ)*t) ≤ (R:ℝ)*s := by
    have h1 : (L:ℝ)*t+1 ≤ (R:ℝ)*s := by exact_mod_cast lb
    have h2 : (L:ℝ)*t ≤ Z := by exact_mod_cast (le_trans (Nat.le_succ _) (lb.trans ub))
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    exact le_trans (add_le_add le_rfl ((div_le_one zp).mpr h2)) h1
  have lower : (n/(c:ℝ))*s ≤ (D:ℝ)*t := by
    rw [div_mul_eq_mul_div,div_le_iff₀ cp]
    have h3 := odd_prime_floor_density hc hu hv big
    have h4 : n*s ≤ D*t*c := by
      calc
        n*s = n*(u+v)*(u+v-1) := by unfold s; ring
        _ ≤ D*c*u*v*(u+v+2) := h3
        _ = _ := by unfold t; ring
    exact_mod_cast h4
  have room' : (R:ℝ) ≤ (1+1/(Z:ℝ))*(x*(n/(c:ℝ))) := by
    simpa only [Z,Nat.cast_mul,Nat.cast_ofNat] using room
  apply le_of_mul_le_mul_right _ tp
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 1+1/(Z:ℝ) by positivity)
  refine scaled.trans ((mul_le_mul_of_nonneg_right room' (Nat.cast_nonneg _)).trans ?_)
  unfold D at lower
  simp only [mul_assoc] at lower ⊢
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lower hx) (by positivity)
