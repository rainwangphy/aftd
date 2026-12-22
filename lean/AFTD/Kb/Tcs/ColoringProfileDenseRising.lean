import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileFactorLimitDirect

/-!
# coloring_profile_dense_rising

Topic: information   Node: 1e6d8eeba1ee

Provenance: helper lemma. Toward the dense factor bound for OP-3937, arXiv:2612.27023, Conjecture VII.14.

Above the mean M, an affine price g+S vq dominated at M by the full-support tilted row charge stays strictly dominated for all v≥M when q(t−v)=Q(t−M), dM≤1 and (d+23/25)M≥2, for 23≤t and 4/3≤M.
-/

set_option maxHeartbeats 2000000
namespace ColoringDense

lemma square {x d y : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hy : 1+(1-d/2)*x ≤ y) : (1+x)^2 ≤ (1+d*x)*y^2 := by
  have h : 0 ≤ 1+(1-d/2)*x := by
    have : 0 ≤ 1-d/2 := by linarith
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h hy 2) (by positivity))
  have h1 : 0 ≤ d*(1-3*d/4)*x^2 :=
    mul_nonneg (mul_nonneg hd (by linarith)) (sq_nonneg x)
  linarith only [h1, show 0 ≤ d*(1-d/2)^2*x^3 by positivity]

lemma rising {t : ℕ} {M v d q Q : ℝ} (ht : 23 ≤ t)
    (hm : 4/3 ≤ M) (hvm : M ≤ v) (hvt : v < t)
    (hd : 0 ≤ d) (hd1 : d*M ≤ 1) (hd2 : 2 ≤ (d+23/25)*M)
    (hQ : 0 < Q) (hq : 0 < q) (he : Q*(t-M) = q*(t-v)) :
    v^2 * Q^(t-2) ≤ M^2*(1+d*(v-M))*q^(t-2) := by
  let k := (t-2)/2
  have ht' : (23 : ℝ) ≤ t := by exact_mod_cast ht
  have hk : (t : ℝ)-3 ≤ 2*k := by
    have : t ≤ 2*k+3 := by unfold k; omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast this)
  have hm0 : 0 < M := by linarith
  have htv : 0 < (t : ℝ)-v := sub_pos.mpr hvt
  have hq' : 1+(v-M)/((t : ℝ)-v) = q/Q := by
    field_simp
    linarith only [he]
  have hu : 0 ≤ (v-M)/((t : ℝ)-v) := div_nonneg (by linarith) htv.le
  have hk' : 23/25*((t : ℝ)-v) ≤ 2*k := by linarith
  have hy : 1+(1-d*M/2)*((v-M)/M) ≤ (q/Q)^k := by
    rw [← hq']
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ (v-M)/((t : ℝ)-v)) k)
    apply add_le_add le_rfl
    rw [← mul_div_assoc,← mul_div_assoc, div_le_div_iff₀ hm0 htv]
    have h : (1-d*M/2)*((t : ℝ)-v) ≤ k*M := by
      linarith only [mul_le_mul_of_nonneg_right hd2 htv.le,
        mul_le_mul_of_nonneg_right hk' hm0.le]
    linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hvm)]
  have h := square (div_nonneg (sub_nonneg.mpr hvm) hm0.le) (mul_nonneg hd hm0.le) hd1 hy
  rw [show 1+(v-M)/M=v/M by field_simp; ring,
    show d*M*((v-M)/M)=d*(v-M) by field_simp,← pow_mul] at h
  have hqd : 1 ≤ q/Q := by rw [← hq']; linarith
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hqd (show k*2 ≤ t-2 by unfold k; omega))
    (show 0 ≤ 1+d*(v-M) from add_nonneg zero_le_one (mul_nonneg hd (sub_nonneg.mpr hvm))))
  rw [div_pow,div_pow] at h'
  field_simp at h'
  linarith only [h']

end ColoringDense

theorem coloring_profile_dense_rising {t : ℕ} {M v d q Q L g S : ℝ} (ht : 23 ≤ t)
    (hm : 4/3 ≤ M) (hvm : M ≤ v) (hvt : v < t)
    (hd : 0 ≤ d) (hd1 : d*M ≤ 1) (hd2 : 2 ≤ (d+23/25)*M)
    (hQ : 0 < Q) (hq : 0 < q) (he : Q*(t-M) = q*(t-v))
    (hL : 0 ≤ L) (hg : 0 ≤ g) (hS : 0 ≤ S)
    (hM : g+S*(M*Q) < Q^t*(t*(1/(M*Q))+L)) :
    g+S*(v*q) < q^t*(t*((1+d*(v-M))/(v*q))+L) := by
  have hm0 : 0 < M := by linarith
  have hv := hm0.trans_le hvm
  have h : Q ≤ q := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hvt)
    linarith only [he,mul_le_mul_of_nonneg_left hvm hQ.le]
  have h1 := ColoringDense.rising ht hm hvm hvt hd hd1 hd2 hQ hq he
  have h2 := ColoringDense.rising ht hm hvm hvt (by positivity : 0 ≤ M⁻¹)
    (by rw [inv_mul_cancel₀ hm0.ne']) (by rw [add_mul,inv_mul_cancel₀ hm0.ne']; linarith) hQ hq he
  rw [show 1+M⁻¹*(v-M)=v/M by field_simp; ring] at h2
  field_simp at h2
  have h3 : v*Q^(t-2) ≤ M*q^(t-2) := h2
  have h4 : v*Q^(t-1) ≤ M*q^(t-1) := by
    have e := mul_le_mul h3 h hQ.le (by positivity)
    rw [show t-1=t-2+1 by omega,pow_succ,pow_succ]
    linarith only [e]
  have h5 := mul_le_mul hvm h hQ.le hv.le
  have trans (u w A : ℝ) (hu : 0 < u) (hw : 0 < w) :
      g+S*(u*w) < w^t*(t*(A/(u*w))+L) ↔
      g/(u*w)+S < (t : ℝ)*(A*w^(t-2)/u^2)+L*(w^(t-1)/u) := by
    rw [← div_lt_div_iff_of_pos_right (mul_pos hu hw),add_div,mul_div_cancel_right₀ _ (mul_pos hu hw).ne']
    rw [show w^t=w^(t-2)*w^2 by rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ t)],
      show t-1=t-2+1 by omega,pow_succ]
    congr 1
    field_simp
    ring
  apply (trans v q _ hv hq).mpr
  have hh := (trans M Q _ hm0 hQ).mp hM
  refine lt_of_le_of_lt (add_le_add_left (div_le_div_of_nonneg_left hg (by positivity) h5) S) ?_
  apply hh.trans_le
  apply add_le_add
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h1]
  · refine mul_le_mul_of_nonneg_left ?_ hL
    rw [div_le_div_iff₀ hm0 hv]
    linarith only [h4]
