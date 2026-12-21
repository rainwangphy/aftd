import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileIntegerResidual
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge
import AFTD.Kb.Tcs.ColoringProfileRationalDiscount
import AFTD.Kb.Tcs.ColoringProfileSmallPrice
import AFTD.Kb.Tcs.ColoringProfileIntegerRowProduct

/-!
# coloring_profile_dual_of_continuous

Topic: information   Node: 0af93969b300

Provenance: helper lemma. Scalar certificate for coloring_profile_shared_budget toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

Let t≥4 and c,Q be natural numbers, 0<z with cz<1, and xz≤(1−(c−x)z)^t for all integers 0≤x<c. Suppose p>0, tp^(t−1)≥1, tz²/p≤ε and coloring_profile_continuous_test t Q p ε holds. Then coloring_profile_integer_dual_test t c z holds.
-/

namespace ColoringSmall

lemma quadratic {t : ℕ} {p x z : ℝ} (ht : 4 ≤ t) (hp : 0 < p) (hx : 0 < x)
    (hxp : x ≤ p) (hz : p-x ≤ z) (hopt : 1 ≤ t*p^(t-1)) :
    (p-x)-(p^t-x^t) ≤ (t : ℝ)/p*z^2 := by
  have hd := sub_nonneg.mpr hxp
  have hh : (t : ℝ)*x^(t-1)*(p-x) ≤ p^t-x^t := by
    have h1 := one_add_mul_le_pow (show -2 ≤ (p-x)/x from
      le_trans (by norm_num) (div_nonneg hd hx.le)) t
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_pos hx t).le
    rw [← mul_pow,show (1+(p-x)/x)*x=p by rw [add_mul,one_mul,div_mul_cancel₀ _ hx.ne']; ring,
      add_mul,one_mul,mul_assoc (t : ℝ),div_mul_eq_mul_div] at h2
    have he : (p-x)*x^t/x = (p-x)*x^(t-1) := by
      apply (div_eq_iff hx.ne').mpr
      rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ t)]
    rw [he] at h2
    linarith only [h2]
  have hrat : 0 ≤ x/p := div_nonneg hx.le hp.le
  have h1 : 1-((t : ℝ)/p)*(p-x) ≤ (t : ℝ)*x^(t-1) := by
    have h2 := one_add_mul_le_pow (show -2 ≤ x/p-1 by linarith) (t-1)
    rw [show 1+(x/p-1)=x/p by ring,Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one] at h2
    have h3 := mul_le_mul_of_nonneg_right hopt (pow_nonneg hrat (t-1))
    rw [one_mul, mul_assoc, ← mul_pow, mul_div_cancel₀ _ hp.ne'] at h3
    refine le_trans ?_ (h2.trans h3)
    field_simp
    linarith only [hxp]
  have h3 := mul_le_mul_of_nonneg_right h1 hd
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hz 2)
    (show 0 ≤ (t : ℝ)/p by positivity)
  linarith only [h3,h4,hh]

lemma radius {t c : ℕ} {z p : ℝ} (ht : 4 ≤ t) (hz : 0 < z) (hcz : c*z < 1)
    (hp : 0 < p) (hopt : 1 ≤ t*p^(t-1))
    (hc : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1 - ((c : ℝ)-x)*z)^t) :
    (c : ℝ)*z ≤ 1-p+p^t+(t : ℝ)/p*z^2 := by
  by_cases h : p ≤ 1-(c : ℝ)*z
  · linarith only [h,show 0 < p^t by positivity,show 0 ≤ (t : ℝ)/p*z^2 by positivity]
  let k := ⌊(p-(1-(c : ℝ)*z))/z⌋₊
  have h1 := (le_div_iff₀ hz).mp (Nat.floor_le
    (div_nonneg (sub_nonneg.mpr (le_of_not_ge h)) hz.le))
  have h2 := (div_lt_iff₀ hz).mp (Nat.lt_floor_add_one ((p-(1-(c : ℝ)*z))/z))
  have h3 : 1-((c : ℝ)-k)*z ≤ p := by unfold k; linarith only [h1]
  have h4 : 0 < 1-((c : ℝ)-k)*z := by
    linarith only [hcz,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hz.le]
  have h5 : (k : ℝ)*z ≤ (1-((c : ℝ)-k)*z)^t := by
    rcases lt_or_ge k c with he|he
    · exact hc k he
    have h6 : (c : ℝ) ≤ k := by exact_mod_cast he
    exact (show (k : ℝ)*z ≤ 1-((c : ℝ)-k)*z by linarith only [hcz]).trans
      (le_self_pow₀ (by nlinarith) (by omega))
  have h6 := quadratic ht hp h4 h3 (show p-(1-((c : ℝ)-k)*z) ≤ z by
    unfold k; linarith only [h2]) hopt
  linarith only [h5,h6]
lemma rounding {s M u : ℝ} (hs : 0 < s) (hu : 0 < u)
    (t Q j : ℕ) (hj : (j : ℝ)*u ≤ Q*M) :
    (s^t)^Q*(s+u)^j ≤
    (Real.exp ((t : ℝ)*Real.log s + M*((Real.log (s+u)-Real.log s)/u)))^Q*s^j := by
  have hpos : 0 ≤ (Real.log (s+u)-Real.log s)/u :=
    div_nonneg (sub_nonneg.mpr (Real.log_le_log hs (le_add_of_nonneg_right hu.le))) hu.le
  have h := mul_le_mul_of_nonneg_right hj hpos
  rw [mul_assoc (j : ℝ) u,mul_div_cancel₀ _ hu.ne'] at h
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow,Real.log_exp]
  linarith only [h]

lemma chord {s M u : ℝ} (hs : 0 < s) (hu : 0 < u) (hum : u ≤ M)
    (t : ℕ) (ht : 4 ≤ t) :
    s^(t-1)*(s+M) ≤ Real.exp ((t : ℝ)*Real.log s + M*((Real.log (s+u)-Real.log s)/u)) := by
  have hm := hu.trans_le hum
  have h2 := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr hs)
    (Set.mem_Ioi.mpr (add_pos hs hm))
    (sub_nonneg.mpr ((div_le_one hm).mpr hum)) (div_nonneg hu.le hm.le)
    (show 1-u/M+u/M = 1 by ring)
  simp only [smul_eq_mul] at h2
  rw [show (1-u/M)*s+u/M*(s+M) = s+u by field_simp; ring] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hm.le
  rw [mul_add,← mul_assoc M (1-u/M),← mul_assoc M (u/M),mul_sub,mul_one,mul_div_cancel₀ _ hm.ne'] at h3
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_exp,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one]
  apply le_of_mul_le_mul_right _ hu
  rw [add_mul,add_mul,mul_assoc M,div_mul_cancel₀ _ hu.ne']
  linarith only [h3]

end ColoringSmall

def coloring_profile_continuous_test (t Q : ℕ) (p ε : ℝ) : Prop :=
  ∀ s h X M D : ℝ, 0 < s → s ≤ 1 → 0 ≤ h → h ≤ s^t →
    h+8*M ≤ (s+8*M)^t → 1-s+h ≤ 1-p+p^t+ε →
    0 < X → 2*X ≤ M → M ≤ ((t : ℝ)-1)*X → M ≤ t*(1-s) →
    1 < 256*(t : ℝ)^2*M → 0 < D →
    let u := min (1-s) X
    (∀ j : ℕ, j ≤ t*Q → (j : ℝ)*u ≤ Q*M → (s^t)^Q*(s+u)^j ≤ D^Q*s^j) →
    ∃ r w l d : ℝ, 0 ≤ r ∧ 0 ≤ w ∧
      h/D + r*t + w*((t : ℝ)*(t-1 : ℝ)) + l*X + d*M < 1 ∧
      ∀ b : ℕ, 2 ≤ b → b < t →
        ∀ a y : ℝ, 0 < y → y ≤ a → a ≤ u →
          min (ColoringRational.upper (X-b*a+(b-1 : ℝ)*y) / (s+a)^b) (1/D) ≤
            r*(b/a) + w*((b : ℝ)*(b-1 : ℝ)/y) + l + d*b

theorem coloring_profile_dual_of_continuous {t c Q : ℕ} {z p ε : ℝ}
    (ht : 4 ≤ t) (hz : 0 < z) (hcz : c*z < 1) (hp : 0 < p) (hopt : 1 ≤ t*p^(t-1))
    (hzε : (t : ℝ)/p*z^2 ≤ ε)
    (hcore : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1 - ((c : ℝ)-x)*z)^t)
    (htest : coloring_profile_continuous_test t Q p ε) :
    coloring_profile_integer_dual_test t c z := by
  intro k n m hk hn hm hm' hm'' s X M u D
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have hX : 0 < X := mul_pos hn' hz
  have htwo : 2*X ≤ M := by
    unfold X M
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hz.le
  have hM : 0 < M := (by positivity : 0 < 2*X).trans_le htwo
  have hM' : M ≤ ((t : ℝ)-1)*X := by
    unfold M X
    rw [← mul_assoc,← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ t)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm') hz.le
  have hM'' : M ≤ t*(1-s) := by
    unfold M s
    rw [sub_sub_cancel,← mul_assoc,← Nat.cast_sub hk.le]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm'') hz.le
  have hs : 0 < s := by
    unfold s
    linarith only [hcz,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hz.le]
  have hs' : s ≤ 1 := sub_le_self _ (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hk.le)) hz.le)
  have hu : 0 < u := lt_min (mul_pos (sub_pos.mpr (by exact_mod_cast hk)) hz) hX
  have hD : 0 < D := Real.exp_pos _
  have hgeneral (x : ℕ) : (x : ℝ)*z ≤ (1-((c : ℝ)-x)*z)^t := by
    rcases lt_or_ge x c with h|h
    · exact hcore x h
    have h1 : (c : ℝ) ≤ x := by exact_mod_cast h
    have h2 : 1 ≤ 1-((c : ℝ)-x)*z := by nlinarith
    exact (show (x : ℝ)*z ≤ 1-((c : ℝ)-x)*z by linarith only [hcz]).trans
      (le_self_pow₀ h2 (by omega))
  have hstep : (k : ℝ)*z+8*M ≤ (s+8*M)^t := by
    have hh := hgeneral (k+8*m)
    push_cast at hh
    unfold M s
    convert! hh using 1
    · ring
    · congr 1; ring
  by_cases hbig : 1 < 256*(t : ℝ)^2*M
  · have hR : 1-s+(k : ℝ)*z ≤ 1-p+p^t+ε := by
      unfold s
      linarith only [ColoringSmall.radius ht hz hcz hp hopt hcore,hzε]
    have h := htest s (k*z) X M D hs hs' (by positivity) (hcore k hk) hstep hR hX
      htwo hM' hM'' hbig hD
    dsimp only at h
    rw [show 1-s = ((c : ℝ)-k)*z by unfold s; ring] at h
    obtain ⟨r,w,l,d,hr,hw,hsum,hb⟩ := h (fun j _ hj => ColoringSmall.rounding hs hu t Q j hj)
    refine ⟨r,w,l,d,hr,hw,hsum,?_⟩
    intro b h2 hlt _ _ a y hy hya ha _
    have hpos := hz.trans_le (hy.trans hya)
    exact le_trans (min_le_min (div_le_div_of_nonneg_right
      (coloring_profile_rational_discount _) (by positivity)) (min_le_right _ _))
      (hb b h2 hlt a y (hz.trans_le hy) hya ha)
  obtain ⟨d,hd0,hcost,hbnd⟩ := coloring_profile_small_price t ht s M (k*z) hs hs' hM
    (le_of_not_gt hbig) (hcore k hk) hstep
  have hd : s^(t-1)*(s+M) ≤ D := ColoringSmall.chord hs hu
    ((min_le_right _ X).trans (by linarith only [htwo,hX])) t ht
  refine ⟨0,0,0,d,le_rfl,le_rfl,?_,?_⟩
  · simp only [zero_mul,add_zero]
    exact lt_of_le_of_lt (add_le_add
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hd) le_rfl) hcost
  intro b hb hb' _ _ a y hy hya _ _
  have ha' := hz.trans_le (hy.trans hya)
  have hW : s ≤ ColoringInteger.W s z a :=
    (le_add_of_nonneg_right ha'.le).trans
      (le_add_of_nonneg_right (mul_nonneg hs.le (le_max_left ..)))
  simp only [zero_mul,zero_add]
  exact (min_le_of_right_le (min_le_of_left_le
    ((one_div_le_one_div_of_le (pow_pos hs b) (pow_le_pow_left₀ hs.le hW b)).trans
      (hbnd b hb hb'))))
