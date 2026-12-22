import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040MixedMidpointCost
import AFTD.Kb.Tcs.Op4040RadialSquareFactorization
import AFTD.Kb.Tcs.Op3583RadialTermPos
import AFTD.Kb.Tcs.Op3583RadialTerm
import AFTD.Kb.Tcs.Op4040FactorMass
import AFTD.Kb.Tcs.Op4040HarmonicMidpoint
import AFTD.Kb.Tcs.C

/-!
# op4040_mixed_mass

Topic: combinatorics   Node: 28cacd5e620d

Provenance: helper lemma. OP-4040, IN-2560. Mixed radial midpoint route related to arXiv:2612.17520 and arXiv:2612.00830. For background on the continued fraction see https://www.mdpi.com/2227-7390/10/20/3903 Example 2.

For d at least two, p at least two and 0≤x<y, define G(t) to be the radial polynomial of index p evaluated at cosh t. Take the nonnegative z equal to zero if x is zero, otherwise positive at the arithmetic mean of the coordinates 1/(sinh² t cosh^(2p−2) t) of x and y. Then G(x)G(y)/G(z)² is strictly less than cosh(p(y−x)).
-/

set_option maxHeartbeats 2800000
namespace MixedMass
open Real Finset

lemma zero (p : ℕ) (hp : 2 ≤ p) (x : ℝ) (hx : 0 < x) :
    cosh x^p < cosh (p*x) := by
  induction p, hp using Nat.le_induction with
  | base =>
    rw [Nat.cast_ofNat,cosh_two_mul]
    linarith [sq_pos_of_pos (sinh_pos_iff.mpr hx)]
  | succ n hn ih =>
    have a : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul,cosh_add]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right ih (cosh_pos _))
      (le_add_of_nonneg_right (mul_nonneg (sinh_pos_iff.mpr (mul_pos a hx)).le (sinh_pos_iff.mpr hx).le))

lemma product (d : ℝ) (hd : 2 ≤ d) (p : ℕ) (X Y M : ℝ)
    (hx : 1 ≤ X) (hy : 1 ≤ Y) (hm : 1 ≤ M)
    (h : M^2*(X^2+Y^2) ≤ 2*X^2*Y^2) :
    let G := op3583_radial_term d p p
    G X * G Y / G M^2 ≤ (X*Y/M^2)^p := by
  intro G
  have a : 0 < X := lt_of_lt_of_le one_pos hx
  have b : 0 < Y := lt_of_lt_of_le one_pos hy
  have e : 0 < M := lt_of_lt_of_le one_pos hm
  have pm : 0 < G M := op3583_radial_term_pos hd le_rfl hm
  obtain ⟨c,hc,eq⟩ := op4040_radial_square_factorization hd (le_rfl : p ≤ p)
  have r : (∏ i, (X^2+c i)*(Y^2+c i)*(M^2)^2) ≤
      ∏ i, X^2*Y^2*(M^2+c i)^2 := by
    refine prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
    · have := hc i; positivity
    · exact op4040_factor_mass _ _ _ _ (by positivity) (by positivity) (by positivity) (hc i) h
  simp only [prod_mul_distrib, prod_pow, prod_const,card_univ,Fintype.card_fin,←eq] at r
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  change (op3583_radial_term d p p X * op3583_radial_term d p p Y * (M^2)^p)^2 ≤
    ((X*Y)^p * (op3583_radial_term d p p M)^2)^2
  simp only [mul_pow,pow_right_comm _ p 2] at r ⊢
  exact r
end MixedMass

open Real in
theorem op4040_mixed_mass (d : ℝ) (hd : 2 ≤ d) (p : ℕ) (hp : 2 ≤ p)
    (x y z : ℝ) (hx : 0 ≤ x) (hxy : x < y) (hz : 0 ≤ z)
    (h0 : x=0 → z=0)
    (he : 0 < x → 0 < z ∧ 2/((sinh z)^2*(cosh z)^(2*(p-1))) =
      1/((sinh x)^2*(cosh x)^(2*(p-1))) + 1/((sinh y)^2*(cosh y)^(2*(p-1)))) :
    let G := fun t => op3583_radial_term d p p (cosh t)
    G x*G y/(G z)^2 < cosh (p*(y-x)) := by
  intro G
  have hy := hx.trans_lt hxy
  have st (t : ℝ) (ht : 0 < t) : 1 < cosh t := by
    simpa only [cosh_zero] using cosh_strictMonoOn (Set.mem_Ici.mpr le_rfl) ht.le ht
  have sq (t : ℝ) (ht : 0 < t) : 1 < cosh t^2 := one_lt_pow₀ (st t ht) (by decide)
  refine lt_of_le_of_lt (MixedMass.product d hd p _ _ _ (one_le_cosh x) (one_le_cosh y) (one_le_cosh z) ?_) ?_
  · rcases hx.eq_or_lt with rfl|px
    · rw [h0 rfl,cosh_zero]
      linarith [sq y hy]
    obtain ⟨pz,e⟩ := he px
    refine op4040_harmonic_midpoint p hp _ _ _ (sq x px) (sq y hy) (sq z pz) ?_
    simpa only [sinh_sq,pow_mul] using e
  · rcases hx.eq_or_lt with rfl|px
    · simpa only [h0 rfl,cosh_zero,one_mul,one_pow,div_one,sub_zero] using MixedMass.zero p hp y hy
    obtain ⟨pz,e⟩ := he px
    exact op4040_mixed_midpoint_cost p hp x y _ px hxy (st z pz) (by rwa [←sinh_sq])
