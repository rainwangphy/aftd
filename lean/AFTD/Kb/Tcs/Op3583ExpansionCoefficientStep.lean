import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583ExpansionCoefficient
import AFTD.Kb.Tcs.Op3583RadialRecOde
import AFTD.Kb.Tcs.Op3583RadialRec

/-!
# op3583_expansion_coefficient_step

Topic: combinatorics   Node: 47dad6ffc110

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

Raising p and j together, the new coefficient has derivative p+1 times the previous one on t ≥ 1. At t = 1 the two coefficients are related by the gap in angular eigenvalues.
-/

open Finset Filter Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

theorem op3583_expansion_coefficient_step (d : ℝ) (hd : 2 ≤ d)
    (p j : ℕ) (hj : j ≤ p) :
    (∀ t ≥ 1, HasDerivAt (op3583_expansion_coefficient d (p+1) (j+1))
      (((p:ℝ)+1)*op3583_expansion_coefficient d p j t) t) ∧
    op3583_expansion_coefficient d (p+1) (j+1) 1 * (((p:ℝ)+1)*(p+d-1) -
      ((p:ℝ)-j)*(p-j+d-2)) =
    ((p:ℝ)+1)*(2*p+d-1)*op3583_expansion_coefficient d p j 1 := by
  let b := 2*((p:ℝ)+1)+d-3
  have he : b-2 = 2*(p:ℝ)+d-3 := by unfold b; ring
  have hj' : (j:ℝ) ≤ p := by exact_mod_cast hj
  have h : ((p:ℝ)+1)*(p.choose j:ℝ) = ((p+1).choose (j+1):ℝ)*(j+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq p j
  constructor
  · intro t ht
    have hp : 2*((j+1:ℕ):ℝ)-1 ≤ 2*((p+1:ℕ):ℝ)+d-3 := by push_cast; linarith
    have H := (op3583_radial_rec_ode (j+1) _ hp t ht).2.2.2.1
    unfold op3583_expansion_coefficient
    convert! H.const_mul (((p+1).choose (j+1)):ℝ) using 1
    change _ = _ * (((j:ℝ)+1) * (op3583_radial_rec j (2*((p+1:ℕ):ℝ)+d-3-2) t).1)
    push_cast
    rw [show 2*((p:ℝ)+1)+d-3-2 = 2*(p:ℝ)+d-3 from he,← mul_assoc,h]
    ring
  have hb : 0 < b-j := by unfold b; linarith
  unfold op3583_expansion_coefficient
  rw [Nat.cast_add,Nat.cast_one]
  change _ * ((b*1*(op3583_radial_rec j (b-2) 1).1 -
    ((1:ℝ)^2-1)*(op3583_radial_rec j (b-2) 1).2)/(b-j)) * _ = _
  rw [he,show ((p:ℝ)+1)*(p+d-1) - ((p:ℝ)-j)*(p-j+d-2) =
    (j+1)*(b-j) by unfold b; ring]
  rw [show 2*(p:ℝ)+d-1 = b by unfold b; ring]
  field_simp
  linear_combination -(b * (op3583_radial_rec j (2*p+d-3) 1).1) * h
