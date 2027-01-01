import AFTD.Prelude

/-!
# odd_prime_scale_bounds

Topic: graphs   Node: 7ac41025ca65

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. The normalized model tests the cofactor demands of two prime groups at every scale.

Suppose m,p,q,r,s,k are naturals with 4 ≤ p < q ≤ 2p, r ≥ p, s ≥ q and k positive. Assume 2k − 1 + 1/4 < 2m(p/r)(q/s) and m times the square of each of p/r and q/s exceeds two, all in the reals. At order n = m p q − 1 the three numbers r², s² and r s (2k − 1) are strictly below 2n.
-/

theorem odd_prime_scale_bounds {m p q r s k : ℕ}
    (hp : 4 ≤ p) (hpq : p < q) (hq : q ≤ 2*p)
    (hr : p ≤ r) (hs : q ≤ s) (hk : 0 < k)
    (h1 : 2*(k:ℝ)-1+1/4 < 2*m*((p:ℝ)/r)*((q:ℝ)/s))
    (h2 : 2 < (m:ℝ)*((p:ℝ)/r)^2) (h3 : 2 < (m:ℝ)*((q:ℝ)/s)^2) :
    r*r < 2*(m*(p*q)-1) ∧ s*s < 2*(m*(p*q)-1) ∧
    r*s*(2*k-1) < 2*(m*(p*q)-1) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hs' : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have h2' : 2*(r*r) < m*(p*p) := by
    field_simp at h2
    exact_mod_cast (show 2*((r:ℝ)*r) < m*((p:ℝ)*p) by linarith only [h2])
  have h3' : 2*(s*s) < m*(q*q) := by
    field_simp at h3
    exact_mod_cast (show 2*((s:ℝ)*s) < m*((q:ℝ)*q) by linarith only [h3])
  have bs : 2*(s*s) < 2*(m*(p*q)) := by
    refine h3'.trans_le ?_
    calc
      _ ≤ m * ((2*p)*q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq)
      _ = _ := by ring
  have br := h2'.trans_le (Nat.mul_le_mul_left m (Nat.mul_le_mul_left p hpq.le))
  have h1' : 4*(r*s*(2*k-1)) + r*s < 8*(m*(p*q)) := by
    suffices h : (4:ℝ)*(r*s*(((2*k-1:ℕ):ℝ))) + r*s < 8*(m*((p:ℝ)*q)) by exact_mod_cast h
    rw [Nat.cast_sub (by omega : 1 ≤ 2*k)]
    push_cast
    field_simp at h1
    linarith only [h1]
  have hprod : 4*4 ≤ r*s := Nat.mul_le_mul (by omega) (by omega)
  omega
