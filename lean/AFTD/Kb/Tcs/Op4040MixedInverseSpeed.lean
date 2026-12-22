import AFTD.Prelude

/-!
# op4040_mixed_inverse_speed

Topic: combinatorics   Node: ce39066cc1c3

Provenance: helper lemma. OP-4040. IN-2547. Mixed midpoint approach. This step connects the all-degree radial moment polynomials to the scalar derivative test. See experiments 73124 and 73151.

Every positive continuous inverse h on the positive ray to t^p/(1+t)^(p−1) has derivative ((1+h)/h)^p h/(h+p) there for p at least two.
-/

set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
open Real Filter Topology

theorem op4040_mixed_inverse_speed (p : ℕ) (hp : 2 ≤ p) (h : ℝ → ℝ)
    (hc : ContinuousOn h (Set.Ioi 0)) (hh : ∀ x : ℝ, 0 < x → 0 < h x)
    (he : ∀ x : ℝ, 0 < x → (h x)^p/(1+h x)^(p-1) = x)
    (x : ℝ) (hx : 0 < x) :
    HasDerivAt h (((1+h x)/h x)^p * h x / (h x+p)) x := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, p=n+2 := ⟨p-2,by omega⟩
  let f := fun t : ℝ => t^(n+2)/(1+t)^(n+1)
  have ht := hh x hx
  have d : HasDerivAt f (((h x)/(1+h x))^(n+2) * ((h x+(n+2:ℕ))/h x)) (h x) := by
    convert! (((hasDerivAt_id' (h x)).pow (n+2)).div
      (((hasDerivAt_id' (h x)).const_add 1).pow (n+1)) (by simp only [Pi.pow_apply]; positivity)) using 1
    simp only [Pi.pow_apply,show n+2-1 = n+1 by omega,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,div_pow,pow_succ]
    field_simp
    ring
  have l : ∀ᶠ t in 𝓝 x, f (h t) = t := by
    filter_upwards [lt_mem_nhds hx] with y hy using he _ hy
  have a := d.of_local_left_inverse (hc.continuousAt (isOpen_Ioi.mem_nhds hx)) (by positivity) l
  convert! a using 1
  rw [mul_inv_rev,←inv_pow,inv_div,inv_div]
  ring
