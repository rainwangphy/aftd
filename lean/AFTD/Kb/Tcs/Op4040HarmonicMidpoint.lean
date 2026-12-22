import AFTD.Prelude

/-!
# op4040_harmonic_midpoint

Topic: combinatorics   Node: 041f594af480

Provenance: helper lemma. OP-4040. IN-2547. Mixed midpoint approach. This step connects the all-degree radial moment polynomials to the scalar derivative test. See experiments 73124 and 73151.

If U,V,M are greater than one and the coordinate 1/((t−1)t^(p−1)) of M is the average of those of U and V, then M is at most their harmonic mean.
-/

set_option maxHeartbeats 2500000
namespace CoordinateHarmonic

lemma mean (p : ℕ) (u v w a b c : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (ha : 0 < a) (hb : 0 < b)
    (eu : a*(1-u)=u^p) (ev : b*(1-v)=v^p) (ew : c*(1-w)=w^p)
    (e : 2*c=a+b) (lu : u < 1) (lv : v < 1) : u+v ≤ 2*w := by
  have r : 0 ≤ (u-v)*(a-b) := by
    rcases le_total u v with h|h
    · apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      have h1 := pow_le_pow_left₀ hu.le h p
      apply sub_nonpos.mpr
      apply le_of_mul_le_mul_right _ (sub_pos.mpr lv)
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith) ha.le)
        (eu.trans_le (h1.trans_eq ev.symm))
    · apply mul_nonneg (sub_nonneg.mpr h)
      have h1 := pow_le_pow_left₀ hv.le h p
      apply sub_nonneg.mpr
      apply le_of_mul_le_mul_right _ (sub_pos.mpr lu)
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hb.le)
        (ev.trans_le (h1.trans_eq eu.symm))
  by_contra! h
  have hw' : w < (u+v)/2 := by linarith
  have j := pow_le_pow_left₀ hw.le hw'.le p
  have k := (convexOn_pow (𝕜:=ℝ) p).2 (Set.mem_Ici.mpr hu.le) (Set.mem_Ici.mpr hv.le)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at k
  rw [show (1:ℝ)/2*u+1/2*v=(u+v)/2 by ring] at k
  have ec := mul_lt_mul_of_pos_right hw' (show 0 < c by linarith)
  have ec' := congrArg (fun z => z*(u+v)) e
  linarith only [eu,ev,ew,e,ec,ec',j,k,r]

end CoordinateHarmonic

theorem op4040_harmonic_midpoint (p : ℕ) (hp : 2 ≤ p) (U V M : ℝ)
    (hu : 1 < U) (hv : 1 < V) (hm : 1 < M)
    (he : 2/((M-1)*M^(p-1)) = 1/((U-1)*U^(p-1)) + 1/((V-1)*V^(p-1))) :
    M*(U+V) ≤ 2*U*V := by
  have u : 0 < U := by linarith
  have v : 0 < V := by linarith
  have m : 0 < M := by linarith
  have id (t : ℝ) (ht : 1 < t) :
      1/((t-1)*t^(p-1))*(1-t⁻¹)=(t⁻¹)^p := by
    have pt : 0 < t := by linarith
    rw [inv_pow,show t^p=t^(p-1)*t by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p)]]
    have := sub_pos.mpr ht
    field_simp
  have a := CoordinateHarmonic.mean p _ _ _ _ _ _
    (inv_pos.mpr u) (inv_pos.mpr v) (inv_pos.mpr m)
    (by have := sub_pos.mpr hu; positivity) (by have := sub_pos.mpr hv; positivity)
    (id U hu) (id V hv) (id M hm) (by rw [←he]; ring)
    (inv_lt_one_of_one_lt₀ hu) (inv_lt_one_of_one_lt₀ hv)
  field_simp at a
  linarith only [a]
