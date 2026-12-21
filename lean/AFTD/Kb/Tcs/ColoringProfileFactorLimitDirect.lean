import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileFactorOfLimit
import AFTD.Kb.Tcs.ColoringProfileFactorBridge
import AFTD.Kb.Tcs.ColoringProfilePairCharge
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge

/-!
# coloring_profile_factor_limit_direct

Topic: information   Node: 15220de80bd5

Provenance: helper lemma. Harmonic row factors and effective incidence mass toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

For t≥4, 1≤M<tR and R<1, let Q=(1−R)t/(t−M) and take k≥0 with kM≤1. If M<tQ^(t−1), k≤1/M+1/(t−M)−1/(tR−M) and ta<2(1−R+a)²(1+k(ta/(1−R+a)−M)) throughout 0<a≤R, then the continuous factor limit test holds at R,M.
-/

namespace ColoringFactor

lemma rising_power {t : ℕ} {M v s : ℝ} (ht : 4 ≤ t)
    (hm : 1 ≤ M) (hmv : M ≤ v) (hvt : v < t) (hs : 0 < s) :
    M*(s*t/(t-M))^(t-1) ≤ v*(s*t/(t-v))^(t-1) ∧
    v*(s*t/(t-M))^(t-1) ≤ M*(s*t/(t-v))^(t-1) := by
  have hM := zero_lt_one.trans_le hm
  have ht0 := (hM.trans_le hmv).trans hvt
  have htM := sub_pos.mpr (hmv.trans_lt hvt)
  have htv := sub_pos.mpr hvt
  have hx : 0 ≤ (v-M)/((t : ℝ)-v) := div_nonneg (sub_nonneg.mpr hmv) htv.le
  have hh := one_add_mul_le_pow (show -2 ≤ (v-M)/((t : ℝ)-v) by linarith) (t-1)
  rw [Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one] at hh
  have h1 : v ≤ M*(1+((t : ℝ)-1)*((v-M)/(t-v))) := by
    rw [← mul_div_assoc,mul_add,mul_one,← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ htv]
    linarith only [mul_nonneg (sub_nonneg.mpr hmv)
      (show 0 ≤ M*((t : ℝ)-1)-((t : ℝ)-v) by
        linarith only [hmv,mul_nonneg (sub_nonneg.mpr hm) ht0.le])]
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hh hM.le)
  have h3 := mul_le_mul_of_nonneg_right h2
    (show 0 ≤ (s*t/(t-M))^(t-1) by positivity)
  rw [mul_assoc M,← mul_pow,show (1+(v-M)/((t : ℝ)-v))*(s*t/(t-M)) = s*t/(t-v) by
    field_simp; ring] at h3
  have h4 : 0 ≤ (s*t/(t-M))^(t-1) := by positivity
  exact ⟨(mul_le_mul_of_nonneg_right hmv h4).trans (h3.trans
    (mul_le_mul_of_nonneg_right hmv (by positivity))),h3⟩

lemma falling_endpoint {t T M v k : ℝ}
    (hMT : M < T) (hT : T < t) (hvm : v < M) (hk : k*M ≤ 1)
    (hD : k*M*(t-M)*(T-M) ≤ t*(T-M)-M*(t-M)) :
    (T-v)*v*(t-M) ≤ M*(T-M)*(t-v)*(1+k*(v-M)) := by
  have hd : 0 ≤ t-M-k*M*(T-M) := by
    linarith only [hT,mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hMT.le)]
  linarith only [mul_le_mul_of_nonneg_right hD (sub_nonneg.mpr hvm.le),
    mul_nonneg hd (sq_nonneg (M-v))]

lemma log_segment {t T M v B q Q : ℝ}
    (ht : 0 < t) (hB : 0 < B) (hBt : B ≤ t)
    (hq : 0 < q) (hQ : 0 < Q) (htT : T < t)
    (he : q*(t-v) = t-T) (he' : Q*(t-M) = t-T)
    (hcap : B*(T-v) = t*(T-M)) :
    t*Real.log Q ≤ B*Real.log q := by
  have h1 : 0 ≤ B/t := by positivity
  have h2 : 0 ≤ 1-B/t := sub_nonneg.mpr ((div_le_one ht).mpr hBt)
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr (inv_pos.mpr hq))
    (Set.mem_Ioi.mpr zero_lt_one) h1 h2 (by ring)
  have hi : B/t*q⁻¹+(1-B/t)*1 = Q⁻¹ := by
    have hu : q⁻¹ = (t-v)/(t-T) := (eq_div_iff (sub_pos.mpr htT).ne').mpr
      (by rw [← he,inv_mul_cancel_left₀ hq.ne'])
    have hv : Q⁻¹ = (t-M)/(t-T) := (eq_div_iff (sub_pos.mpr htT).ne').mpr
      (by rw [← he',inv_mul_cancel_left₀ hQ.ne'])
    rw [hu,hv]
    have hh := sub_pos.mpr htT
    field_simp
    linarith only [hcap]
  simp only [smul_eq_mul,hi,Real.log_inv,Real.log_one,mul_zero,add_zero] at hlog
  have hd := mul_le_mul_of_nonneg_left hlog ht.le
  rw [← mul_assoc,mul_div_cancel₀ _ ht.ne'] at hd
  linarith only [hd]

end ColoringFactor

theorem coloring_profile_factor_limit_direct {t : ℕ} {R M k : ℝ}
    (ht : 4 ≤ t) (hR : R < 1) (hm : 1 ≤ M) (hMT : M < t*R)
    (hk : 0 ≤ k) (hkM : k*M ≤ 1)
    (hD : k*M*(t-M)*(t*R-M) ≤ t*(t*R-M)-M*(t-M))
    (hfull : M < t*((1-R)*t/(t-M))^(t-1))
    (hshort : ∀ a : ℝ, 0 < a → a ≤ R →
      t*a < 2*(1-R+a)^2*(1+k*(t*(a/(1-R+a))-M))) :
    coloring_profile_factor_limit t R M := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hs : 0 < 1-R := sub_pos.mpr hR
  have hTt : (t : ℝ)*R < t := mul_lt_of_lt_one_right ht0 hR
  have hm0 := zero_lt_one.trans_le hm
  have htm := sub_pos.mpr (hMT.trans hTt)
  let T := (t : ℝ)*R
  let s := 1-R
  let Q := s*t/(t-M)
  have hQ : 0 < Q := div_pos (mul_pos hs ht0) htm
  have hQe : Q*(t-M) = t-T := by
    unfold Q s T
    rw [div_mul_cancel₀ _ htm.ne']
    ring
  let r := (1-k*M)/(t : ℝ)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hkM) ht0.le
  refine ⟨r,0,k,0,hr,le_rfl,le_rfl,?_,?_⟩
  · unfold r
    rw [div_mul_cancel₀ _ ht0.ne',zero_mul]
    linarith
  intro b hb hbt a y X hy hya ha1 hmin hmax hax hu
  have ha := hy.trans_le hya
  let q := s+a
  have hq : 0 < q := add_pos hs ha
  let C := r*a⁻¹+k*q⁻¹
  let v := (t : ℝ)*(a/q)
  have hv : 0 < v := by unfold v; positivity
  have hvt : v < t := mul_lt_of_lt_one_right ht0 ((div_lt_one hq).mpr
    (by unfold q s; linarith))
  have htv := sub_pos.mpr hvt
  have he : q*v = t*a := by unfold v; field_simp
  have hqe : q*(t-v) = t-T := by
    rw [mul_sub,he]
    unfold T q s
    ring
  have hC : C*(t*a) = 1+k*(v-M) := by unfold C v r; field_simp; ring
  have h2 : 1 < 2*q^2*C := by
    have h1 := hshort a ha (by linarith only [ha1])
    apply lt_of_mul_lt_mul_right _ (mul_pos ht0 ha).le
    rw [one_mul,mul_assoc _ C,hC]
    exact h1
  have hc := pos_of_mul_pos_right (zero_lt_one.trans h2) (by positivity)
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hlog2 := Real.log_lt_log zero_lt_one h2
  rw [Real.log_one,Real.log_mul (by positivity) hc.ne',Real.log_mul (by positivity)
    (by positivity),Real.log_pow,Nat.cast_ofNat] at hlog2
  have hlog : 0 < Real.log b + b*Real.log q + Real.log C := by
    rcases le_or_gt M v with h|h
    · have hpow := (ColoringFactor.rising_power ht hm h hvt hs).2
      have hqform : (1-R)*t/(t-v) = q := (div_eq_iff htv.ne').mpr (by
        rw [hqe]; unfold T; ring)
      rw [hqform] at hpow
      have hlarge : v < (t : ℝ)*q^(t-1) := by
        apply lt_of_mul_lt_mul_left _ hm0.le
        linarith only [mul_lt_mul_of_pos_left hfull hv,mul_le_mul_of_nonneg_left hpow ht0.le]
      have hlong : 1 < (t : ℝ)*q^t*C := by
        have h1 := mul_lt_mul_of_pos_left hlarge hq
        rw [he,mul_left_comm q,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ t)] at h1
        linarith only [mul_lt_mul_of_pos_left h1 hc,hC,mul_nonneg hk (sub_nonneg.mpr h)]
      have he' := Real.log_lt_log zero_lt_one hlong
      rw [Real.log_one,Real.log_mul (by positivity) hc.ne',Real.log_mul ht0.ne'
        (by positivity),Real.log_pow] at he'
      exact ColoringFactor.segment hb' (by exact_mod_cast hbt) hlog2 he'
    let B := (t : ℝ)*(T-M)/(T-v)
    have hmT : 0 < T-M := sub_pos.mpr hMT
    have hvT : 0 < T-v := sub_pos.mpr (h.trans hMT)
    have hB : 0 < B := by unfold B; positivity
    have heB : B*(T-v) = t*(T-M) := div_mul_cancel₀ _ hvT.ne'
    have hBt : B ≤ (t : ℝ) := (div_le_iff₀ hvT).mpr
      (mul_le_mul_of_nonneg_left (by linarith) ht0.le)
    have hbB : (b : ℝ) ≤ B := by
      apply (le_div_iff₀ hvT).mpr
      change M ≤ b*(a/q)+((t : ℝ)-b)*R at hmax
      unfold T v
      linarith only [mul_le_mul_of_nonneg_left hmax ht0.le]
    have h1 := ColoringFactor.falling_endpoint hMT hTt h hkM hD
    have hmain : 1 < B*Q^t*C := by
      have hY : (T-v)*v*(t-M) ≤ M*(T-M)*(t-v)*(C*(t*a)) := by rw [hC]; exact h1
      have hV : (T-v)*(t-M) ≤ M*(T-M)*(t-v)*C*q := by
        rw [← he] at hY
        apply le_of_mul_le_mul_right _ hv
        linarith only [hY]
      have hW : 1 ≤ B*(M*Q/t)*C := by
        apply le_of_mul_le_mul_right _ (mul_pos hvT htm)
        rw [one_mul]
        have hden : B*(M*Q/t)*C*((T-v)*(t-M)) = M*(T-M)*C*(t-T) := by
          rw [show B*(M*Q/t)*C*((T-v)*(t-M)) = (B*(T-v))*(Q*(t-M))*M*C/t by ring,heB,hQe]
          field_simp
        rw [hden]
        linarith only [hV,congrArg (fun u : ℝ => M*(T-M)*C*u) hqe]
      refine hW.trans_lt (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ?_ hB) hc)
      rw [div_lt_iff₀ ht0]
      have hY := mul_lt_mul_of_pos_right hfull hQ
      change M*Q < t*Q^(t-1)*Q at hY
      rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ t)] at hY
      rwa [mul_comm (Q^t)]
    have h1' := Real.log_lt_log zero_lt_one hmain
    rw [Real.log_one,Real.log_mul (by positivity) hc.ne',Real.log_mul hB.ne'
      (by positivity),Real.log_pow] at h1'
    have h2' := ColoringFactor.log_segment ht0 hB hBt hq hQ hTt hqe hQe heB
    exact ColoringFactor.segment hb' hbB hlog2 (by linarith only [h1',h2'])
  rw [← Real.log_pow,← Real.log_mul hb0.ne' (by positivity),← Real.log_mul (by positivity) hc.ne',
    ← Real.log_one,Real.log_lt_log_iff (by positivity) (by positivity)] at hlog
  have hphi : ColoringHarmonic.phi (X-b*a+((b : ℝ)-1)*y) ≤ 1 := by
    by_cases h : 0 ≤ X-b*a+((b : ℝ)-1)*y
    · exact (ColoringPairs.anti h).trans (by simp [ColoringHarmonic.phi])
    rw [ColoringHarmonic.phi,if_pos (le_of_not_ge h)]
  simp only [zero_mul,one_mul,add_zero]
  have hlt : ColoringHarmonic.phi (X-b*a+((b : ℝ)-1)*y)/q^b < b*C := by
    rw [div_lt_iff₀ (by positivity),mul_right_comm]
    exact hphi.trans_lt hlog
  exact ⟨hlt.le,fun _ => hlt⟩
