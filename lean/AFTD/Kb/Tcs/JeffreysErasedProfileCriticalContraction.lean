import AFTD.Prelude
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# jeffreys_erased_profile_critical_contraction

Topic: information   Node: 8ab6774f89aa

Provenance: helper lemma. AFTD research on OP-3413, arXiv:2612.13851, Appendix C equations (19) and (20). Abstract sufficient condition for contraction of the centered binary ratio after an erasure.

Take 0<K≤2, 0<h,r≤1 and 0≤z<1 with 3(1−h)Kr²≤2(2−K)(1−r²). Suppose E,P,B on the real line satisfy E(0)=1 and P(0)=0. On [0,z] assume E′=EP, P′=B and B has derivative at least 2K(2−K)x/(1−x²)³. Also assume 1≤E≤1+Kx²/(2(1−x²)) and P≥0 with P(x)/x≤K(1−x²/3)/(1−x²) on this interval, using totalized division at zero. Then log(1−h+h E(rz))≤hr² log(E(z)).
-/

namespace ErasedProfile
noncomputable section
set_option maxHeartbeats 1800000

def weight (x : ℝ) := (1-x^2/3)/(1-x^2)^2

lemma monoStep {f : ℝ → ℝ} {a b : ℝ} (h : a ≤ b)
    (d : ∀ x ∈ Set.Icc a b, ∃ t : ℝ, HasDerivAt f t x ∧ 0 ≤ t) : f a ≤ f b := by
  have h' : MonotoneOn f (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc ..) ?_ ?_ ?_
    · intro x hx
      obtain ⟨_,df,_⟩ := d x hx
      exact df.continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨_,df,_⟩ := d x (interior_subset hx)
      exact df.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨_,df,p⟩ := d x (interior_subset hx)
      rwa [df.deriv]
  exact h' (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h

lemma wt {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    HasDerivAt weight (2*x*(5-x^2)/(3*(1-x^2)^3)) x := by
  have hn : 0 < 1-x^2 := by nlinarith
  have d := (hasDerivAt_id' x).pow 2
  have e := (d.div_const 3).const_sub (1:ℝ)
  have g := (d.const_sub (1:ℝ)).pow 2
  convert e.div g (by dsimp; positivity) using 1
  all_goals first | rfl | (dsimp; field_simp; ring)

lemma compare {M x : ℝ} (hp : 0 ≤ M) (hx : 0 ≤ x) (hu : x < 1) :
    2*M*(3*x^2*weight x+x^3*(2*x*(5-x^2)/(3*(1-x^2)^3))) ≤
      x * (6*M*x/(1-x^2)^3) := by
  have hn : 0 < 1-x^2 := by nlinarith
  unfold weight
  field_simp
  nlinarith only [mul_nonneg (mul_nonneg hp (show 0 ≤ x^4 by positivity))
    (show 0 ≤ 2-x^2 by linarith)]

lemma first {M b : ℝ} (hp : 0 ≤ M) (hb : b < 1)
    {P B : ℝ → ℝ} (p0 : P 0 = 0)
    (diff : ∀ x ∈ Set.Icc 0 b, HasDerivAt P (B x) x ∧
      ∃ c, HasDerivAt B c x ∧ 6*M*x/(1-x^2)^3 ≤ c)
    (x : ℝ) (hx : x ∈ Set.Icc 0 b) :
    2*M*x^3*weight x ≤ x*B x-P x := by
  let f := fun y : ℝ => (y*B y-P y) - 2*M*(y^3*weight y)
  have key : f 0 ≤ f x := by
    apply monoStep hx.1
    intro y hy
    have h := hy.2.trans hx.2
    have h' := h.trans_lt hb
    obtain ⟨d,c,dc,e⟩ := diff y ⟨hy.1,h⟩
    have dy := hasDerivAt_id' y
    refine ⟨_,(((dy.mul dc).sub d).sub (((dy.pow 3).mul (wt hy.1 h')).const_mul (2*M))),?_⟩
    dsimp
    linarith only [compare hp hy.1 h',mul_le_mul_of_nonneg_left e hy.1]
  simp only [f,p0,zero_mul,sub_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    mul_zero] at key
  linarith only [key]

end
end ErasedProfile

namespace ErasedProfile
noncomputable section
set_option maxHeartbeats 1900000

lemma weight_mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) (hb : b < 1) :
    weight a ≤ weight b := by
  apply monoStep h
  intro x hx
  have p := ha.trans hx.1
  have q := hx.2.trans_lt hb
  refine ⟨_,wt p q,?_⟩
  have a' : 0 < 1-x^2 := by nlinarith
  have b' : 0 < 5-x^2 := by linarith
  positivity

lemma inc {x M z p b w : ℝ} (hx : 0 < x) (hm : 0 ≤ M)
    (l : w ≤ z) (u : 2*M*x^3*z ≤ x*b-p) :
    0 ≤ (b*x-p*1)/x^2 - M*(2*x)*w := by
  rw [sub_nonneg, le_div_iff₀ (by positivity)]
  linarith only [u,mul_le_mul_of_nonneg_left l (show 0 ≤ 2*M*x^3 by positivity)]

lemma scaled {M a b : ℝ} (hp : 0 ≤ M) (ha : 0 < a) (h : a ≤ b) (hb : b < 1)
    {P B : ℝ → ℝ} (p0 : P 0 = 0)
    (diff : ∀ x ∈ Set.Icc 0 b, HasDerivAt P (B x) x ∧
      ∃ c, HasDerivAt B c x ∧ 6*M*x/(1-x^2)^3 ≤ c) :
    M*(b^2-a^2)*weight a ≤ P b/b-P a/a := by
  let f := fun x : ℝ => P x / x - M*x^2*weight a
  have key : f a ≤ f b := by
    apply monoStep h
    intro y hy
    have yp := ha.trans_le hy.1
    have mem : y ∈ Set.Icc (0:ℝ) b := ⟨yp.le,hy.2⟩
    have d := (diff y mem).1
    have dy := hasDerivAt_id' y
    refine ⟨_, (d.div dy yp.ne').sub (((dy.pow 2).const_mul M).mul_const (weight a)), ?_⟩
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
      (inc yp hp (weight_mono ha.le hy.1 (hy.2.trans_lt hb)) (first hp hb p0 diff y mem))
  unfold f at key
  linarith only [key]

end
end ErasedProfile

namespace ErasedProfile
noncomputable section
set_option maxHeartbeats 2000000

lemma estimate {E P x K h : ℝ} (hk : 0 < K) (hx : 0 < x) (hu : x < 1)
    (hl : 0 ≤ h) (hh : h ≤ 1)
    (el : 1 ≤ E) (pl : 0 ≤ P)
    (eu : E-1 ≤ K*x^2/(2*(1-x^2))) (pu : P/x ≤ K*(1-x^2/3)/(1-x^2)) :
    E/(1-h+h*E)*(P/x) ≤ P/x+(1-h)*K^2/2*x^2*weight x := by
  have hn : 0 < 1-x^2 := by nlinarith
  have w : 1 ≤ 1-h+h*E := by nlinarith
  have u : E/(1-h+h*E) ≤ 1+(1-h)*(E-1) := by
    rw [div_le_iff₀ (by linarith)]
    linarith only [mul_le_mul_of_nonneg_left w (mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr el))]
  have p := mul_le_mul eu pu (div_nonneg pl hx.le) (by positivity)
  calc
    _ ≤ (1+(1-h)*(E-1))*(P/x) := mul_le_mul_of_nonneg_right u (by positivity)
    _ = P/x+(1-h)*((E-1)*(P/x)) := by ring
    _ ≤ P/x+(1-h)*(K*x^2/(2*(1-x^2)) * (K*(1-x^2/3)/(1-x^2))) :=
      add_le_add_right (mul_le_mul_of_nonneg_left p (sub_nonneg.mpr hh)) _
    _ = _ := by unfold weight; field_simp

lemma chain {h r b x E P Q : ℝ} (hh : 0 < h) (hr : 0 < r) (hb : 0 < b)
    (hx : x = r*b) (he : 0 < 1-h+h*E)
    (le : E/(1-h+h*E)*(P/x) ≤ Q/b) :
    0 ≤ h*r^2*Q - (0+h*(E*P*r))/(1-h+h*E) := by
  subst x
  have g := mul_le_mul_of_nonneg_left le (show 0 ≤ h*r^2*b by positivity)
  field_simp at g ⊢
  linarith only [mul_le_mul_of_nonneg_left g (show 0 ≤ h*r by positivity)]

end
end ErasedProfile

theorem jeffreys_erased_profile_critical_contraction
    (K h r z : ℝ) (kp : 0 < K) (ku : K ≤ 2)
    (hp : 0 < h) (hu : h ≤ 1) (rp : 0 < r) (ru : r ≤ 1)
    (hz : 0 ≤ z) (hu' : z < 1)
    (crit : 3*(1-h)*K*r^2 ≤ 2*(2-K)*(1-r^2))
    (E P B : ℝ → ℝ) (e0 : E 0 = 1) (p0 : P 0 = 0)
    (diff : ∀ x ∈ Set.Icc 0 z, HasDerivAt E (E x*P x) x ∧ HasDerivAt P (B x) x ∧
      ∃ c, HasDerivAt B c x ∧ 2*K*(2-K)*x/(1-x^2)^3 ≤ c)
    (env : ∀ x ∈ Set.Icc 0 z, 1 ≤ E x ∧ 0 ≤ P x ∧
      E x - 1 ≤ K*x^2/(2*(1-x^2)) ∧ P x/x ≤ K*(1-x^2/3)/(1-x^2)) :
    Real.log (1-h+h*E (r*z)) ≤ h*r^2*Real.log (E z) := by
  let M := K*(2-K)/3
  have mp : 0 ≤ M := div_nonneg (mul_nonneg kp.le (sub_nonneg.mpr ku)) (by norm_num)
  let f := fun y : ℝ => h*r^2*Real.log (E y) - Real.log (1-h+h*E (r*y))
  have main : f 0 ≤ f z := by
    apply ErasedProfile.monoStep hz
    intro y hy
    let x := r*y
    have xe : x = r*y := rfl
    have xp : 0 ≤ x := mul_nonneg rp.le hy.1
    have xy : x ≤ y := mul_le_of_le_one_left hy.1 ru
    have hx : x ∈ Set.Icc 0 z := ⟨xp,xy.trans hy.2⟩
    have yl := hy.2.trans_lt hu'
    have xl := xy.trans_lt yl
    obtain ⟨el,pl,eu,pu⟩ := env x hx
    have ep := zero_lt_one.trans_le (env y hy).1
    have w : 0 < 1-h+h*E x := by nlinarith
    have d := ((diff y hy).1.log ep.ne').const_mul (h*r^2)
    rw [mul_div_cancel_left₀ _ ep.ne'] at d
    have g := ((diff x hx).1.comp y ((hasDerivAt_id' y).const_mul r))
    have t := ((g.const_mul h).const_add (1-h)).log w.ne'
    refine ⟨_, d.sub t, ?_⟩
    simp only [mul_one, Function.comp_apply, id_eq]
    change 0 ≤ h*r^2*P y - h*(E x*P x*r)/(1-h+h*E x)
    rcases hy.1.eq_or_lt with eq|yp
    · simp [x,← eq,p0]
    have xp' := mul_pos rp yp
    have a := ErasedProfile.estimate kp xp' xl hp.le hu el pl eu pu
    have b := ErasedProfile.scaled (P:=P) (B:=B) mp xp' xy yl p0 (by
      intro i hi
      rw [show 6*M=2*K*(2-K) by unfold M; ring]
      exact (diff i ⟨hi.1,hi.2.trans hy.2⟩).2)
    have wp : 0 ≤ ErasedProfile.weight x := by
      unfold ErasedProfile.weight
      exact div_nonneg (by nlinarith) (sq_nonneg _)
    have c : (1-h)*K^2/2*x^2 ≤ M*(y^2-x^2) := by
      unfold M x
      linarith only [mul_le_mul_of_nonneg_right crit (show 0 ≤ K*y^2 by positivity)]
    have l : E x/(1-h+h*E x)*(P x/x) ≤ P y/y := by
      linarith only [a,b,mul_le_mul_of_nonneg_right c wp]
    simpa using ErasedProfile.chain hp rp yp xe w l
  simp only [f,mul_zero,e0,Real.log_one,mul_one,sub_add_cancel,sub_zero,sub_nonneg] at main
  exact main
