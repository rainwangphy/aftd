import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileFactorFull

/-!
# coloring_profile_factor_band

Topic: information   Node: ca6b65bb1bb1

Provenance: helper lemma. Harmonic row factors and effective incidence mass toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

Take 4≤N≤t, 21/10<tR≤W≤min(N,7), 1/25<δ≤13/20 and A≥0. Suppose 2W²−2N+δ(N−4)−2(W−2)/25≤A(W−2) and A²(W−2)<8(δ−1/25)(W−δ+(N−1/50)(W−2)). At K=(W−2)/(2W−2−δ) suppose 2KN≤N−1 and the full endpoint ratio is at most one. Then a factor slope exists at t,R.
-/

namespace ColoringFactor

lemma endpoint_poly {N W T δ A v : ℝ} (hn : 4 ≤ N) (ht : 2 < T) (hw : T ≤ W)
    (hd : 1/25 < δ) (hd' : δ ≤ 13/20) (_hA : 0 ≤ A)
    (hc : 2*W^2-2*N+δ*(N-4)-2/25*(W-2) ≤ A*(W-2))
    (hf : A^2*(W-2) < 8*(δ-1/25)*(W-δ+(N-1/50)*(W-2))) (hv : v ≤ T) :
    let q := 1-(T-v)/N
    let k := (T-2)/(2*T-2-δ)
    v < 2*(1-k*(51/50))*q^2+2*k*v*q := by
  intro q k
  have hn0 : 0 < N := by linarith
  have hd0 : 0 < 2*T-2-δ := by linarith
  have hw0 : 0 < W-2 := by linarith
  have he : 2*T^2-2*N+δ*(N-4)-2/25*(T-2) ≤ A*(T-2) := by
    apply le_of_mul_le_mul_right _ hw0
    linarith only [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr ht.le),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 2-δ by linarith)) (sub_nonneg.mpr hw),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr hw)) hw0.le]
  have hf' : A^2*(T-2) < 8*(δ-1/25)*(T-δ+(N-1/50)*(T-2)) := by
    apply lt_of_mul_lt_mul_right _ hw0.le
    linarith only [mul_lt_mul_of_pos_right hf (sub_pos.mpr ht),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hd.le) (show 0 ≤ 2-δ by linarith)) (sub_nonneg.mpr hw)]
  let y := T-v
  have hy : 0 ≤ y := sub_nonneg.mpr hv
  have hp : 0 < (δ-1/25)*(T-2)*N^2 - A*(T-2)*N*y + 2*(T-δ+(N-1/50)*(T-2))*y^2 := by
    rcases hy.eq_or_lt with h|h
    · rw [← h]
      have hp := mul_pos (mul_pos (sub_pos.mpr hd) (sub_pos.mpr ht)) (sq_pos_of_pos hn0)
      linarith only [hp]
    apply pos_of_mul_pos_right _ (sub_nonneg.mpr hd.le)
    linarith only [mul_lt_mul_of_pos_right hf' (sq_pos_of_pos h),
      mul_nonneg (sub_nonneg.mpr ht.le) (sq_nonneg (2*(δ-1/25)*N-A*y))]
  have he' := mul_le_mul_of_nonneg_right he (mul_nonneg hn0.le hy)
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (mul_nonneg hd0.le (sq_nonneg N))
  rw [show (2*T-2-δ)*N^2*(2*(1-k*(51/50))*q^2+2*k*v*q-v) =
      (δ-1/25)*(T-2)*N^2-(2*T^2-2*N+δ*(N-4)-2/25*(T-2))*N*y+2*(T-δ+(N-1/50)*(T-2))*y^2 by
    unfold y k q
    generalize hP : 2*T-2-δ = P
    have hP0 : 0 < P := hP ▸ hd0
    field_simp
    rw [← hP]
    ring]
  linarith only [hp,he']

lemma endpoint_raise {t N T δ A v : ℝ} (hn : 4 ≤ N) (ht : 2 < T)
    {W : ℝ} (hw : T ≤ W) (hw' : W ≤ N) (hnt : N ≤ t)
    (hd : 1/25 < δ) (hd' : δ ≤ 13/20) (hA : 0 ≤ A)
    (hc : 2*W^2-2*N+δ*(N-4)-2/25*(W-2) ≤ A*(W-2))
    (hf : A^2*(W-2) < 8*(δ-1/25)*(W-δ+(N-1/50)*(W-2))) (hv0 : 0 < v) (hv : v ≤ T) :
    let q := 1-(T-v)/t
    let k := (T-2)/(2*T-2-δ)
    v < 2*(1-k*(51/50))*q^2+2*k*v*q := by
  intro q k
  have hn0 : 0 < N := by linarith
  have hh : 0 < 2*T-2-δ := by linarith
  have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr ht.le) hh.le
  have hk1 : k*(51/50) ≤ 1 := by unfold k; rw [div_mul_eq_mul_div,div_le_one hh]; linarith
  have hq : 0 ≤ 1-(T-v)/N :=
    sub_nonneg.mpr ((div_le_one hn0).mpr (by linarith))
  have hq' : 1-(T-v)/N ≤ q :=
    sub_le_sub_left (div_le_div_of_nonneg_left (sub_nonneg.mpr hv) hn0 hnt) _
  refine (endpoint_poly hn ht hw hd hd' hA hc hf hv).trans_le ?_
  exact add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hq' 2)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hk1)))
    (mul_le_mul_of_nonneg_left hq' (by positivity))

end ColoringFactor

theorem coloring_profile_factor_band {t : ℕ} {R N W δ A : ℝ}
    (hn : 4 ≤ N) (hnt : N ≤ t) (ht : 21/10 < (t : ℝ)*R)
    (hw : (t : ℝ)*R ≤ W) (hw' : W ≤ N) (hw7 : W ≤ 7) (hd : 1/25 < δ) (hd' : δ ≤ 13/20) (hA : 0 ≤ A)
    (hc : 2*W^2-2*N+δ*(N-4)-2/25*(W-2) ≤ A*(W-2))
    (hf : A^2*(W-2) < 8*(δ-1/25)*(W-δ+(N-1/50)*(W-2))) :
    let K := (W-2)/(2*W-2-δ)
    2*K*N ≤ N-1 →
    (1-(51/50)/(t : ℝ))^t+(51/50)*(1-(51/50)/(t : ℝ))^(t-1)/(1-K*(51/50)) ≤ 1 →
    ∃ k : ℝ, coloring_profile_factor_slope t R k := by
  intro K hK hrat
  let T := (t : ℝ)*R
  let k := (T-2)/(2*T-2-δ)
  have ht' : 21/10 < T := ht
  have htw : T ≤ W := hw
  have hn0 : 0 < N := by linarith
  have ht0 := hn0.trans_le hnt
  have hh : 0 < 2*T-2-δ := by linarith
  have hw0 : 0 < 2*W-2-δ := by linarith
  have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr (show 2 ≤ T by linarith)) hh.le
  have hkk : k ≤ K := (div_le_div_iff₀ hh hw0).mpr (by
    linarith only [mul_nonneg (sub_nonneg.mpr htw) (show 0 ≤ 2-δ by linarith)])
  have hK1 : K*(51/50) < 1 := by unfold K; rw [div_mul_eq_mul_div,div_lt_one hw0]; linarith
  have hkK := mul_le_mul_of_nonneg_right hkk (by norm_num : (0 : ℝ) ≤ 51/50)
  have hk1 := hkK.trans_lt hK1
  refine ⟨k,hk,hk1,?_,?_,by linarith,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hn0
    linarith only [mul_le_mul_of_nonneg_right hK ht0.le,hnt,
      mul_le_mul_of_nonneg_right hkk (mul_nonneg hn0.le ht0.le)]
  · have he : 0 ≤ 1-(51/50)/(t : ℝ) := sub_nonneg.mpr ((div_le_one ht0).mpr (by linarith))
    exact (add_le_add_right (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (pow_nonneg he _))
      (sub_pos.mpr hK1) (sub_le_sub_left hkK 1)) _).trans hrat
  · have hpos : 0 < T-51/50 := by linarith
    let D := 2*T-2-δ-(T-2)*(51/50)
    have hpos' : 0 < D := by unfold D; linarith
    have hk' : k/(1-k*(51/50)) = (T-2)/D := by
      have he : (1-k*(51/50))*(2*T-2-δ) = D := by
        rw [sub_mul,one_mul,mul_right_comm k]
        unfold k D
        rw [div_mul_cancel₀ _ hh.ne']
      rw [(eq_div_iff hh.ne').mpr he]
      unfold k
      exact div_div_div_cancel_right₀ hh.ne' _ _
    rw [hk']
    change 1/(T-51/50)+(T-2)/D < 1
    have hdiff : D+(T-2)*(T-51/50) < (T-51/50)*D := by
      unfold D
      linarith only [ht',mul_nonneg (show 0 ≤ T-21/10 by linarith) (show 0 ≤ 7-T by linarith),
        mul_nonneg (show 0 ≤ 13/20-δ by linarith) (show 0 ≤ T-101/50 by linarith)]
    rw [div_add_div _ _ hpos.ne' hpos'.ne',div_lt_one (mul_pos hpos hpos'),one_mul]
    linarith only [hdiff]
  intro x hx hxr
  have hq : 0 < 1-R+x := by
    have hr : R ≤ 1 := le_of_mul_le_mul_left (by rw [mul_one]; exact hw.trans (hw'.trans hnt)) ht0
    linarith
  have h1 := ColoringFactor.endpoint_raise hn (by linarith) hw hw' hnt hd hd' hA hc hf
    (mul_pos ht0 hx) (mul_le_mul_of_nonneg_left hxr ht0.le)
  rw [show 1-((t : ℝ)*R-t*x)/t = 1-R+x by field_simp; ring] at h1
  refine h1.trans_eq ?_
  change 2*(1-k*(51/50))*(1-R+x)^2+2*k*(t*x)*(1-R+x) = _
  field_simp
  ring
