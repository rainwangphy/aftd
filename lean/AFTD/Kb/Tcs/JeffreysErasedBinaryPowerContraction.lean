import AFTD.Prelude
import AFTD.Kb.Tcs.JeffreysBinaryEvenRadialBound
import AFTD.Kb.Tcs.JeffreysCriticalPathContraction
import AFTD.Kb.Tcs.F

/-!
# jeffreys_erased_binary_power_contraction

Topic: information   Node: 3b33a7aa32c4

Provenance: original. Related work: AFTD argument for OP-3413, arXiv:2612.13851, Conjecture 1, Theorem 3 and Appendix C. The paper proves strict excess above the critical order and gives a reduction to binary inputs. This is the missing upper estimate on those inputs.

Let p>1 and 0<h,r<1 satisfy 3(1−h)((2p−1)²−1)r² ≤ 2(3−(2p−1)²)(1−r²). For distinct a,b in (−1,1) define S(x,y)=((1+x)/2)^p ((1+y)/2)^(1−p)+((1−x)/2)^p ((1−y)/2)^(1−p). Then log(1−h+h S(ra,rb))+log(1−h+h S(rb,ra)) ≤ h r² (log S(a,b)+log S(b,a)).
-/

namespace ErasedBinary
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

lemma young {C D T J : ℝ} (cd : D ≤ C) (dp : 0 ≤ D) (ct : C ≤ T) :
    C * (C^2-D^2) ≤ C*(T^2+J^2) - 2*D*T*J := by
  rcases (dp.trans cd).eq_or_lt with h|h
  · have hd : D=0 := by linarith
    rw [hd,← h]
    norm_num
  apply le_of_mul_le_mul_left _ h
  have a : 0 ≤ C^2 - D^2 := sub_nonneg.mpr (pow_le_pow_left₀ dp cd 2)
  have b : 0 ≤ T^2 - C^2 := sub_nonneg.mpr (pow_le_pow_left₀ h.le ct 2)
  linarith only [mul_nonneg a b,sq_nonneg (C*J-D*T)]

lemma comparison {C D T J c h : ℝ} (dp : 0 ≤ D) (cd : D ≤ C) (ct : C ≤ T)
    (dj : D ≤ J) (cp : 1 ≤ c) (hp : 0 ≤ h) (hu : h ≤ 1) :
    c*((1+h*C)*(C^2+D^2)-2*h*C*D^2) ≤ (1+h*C)*(T-C)-h*D*(J-D)
     + c*((1+h*C)*(T^2+J^2)-2*h*D*T*J) := by
  have p := dp.trans cd
  have q := dp.trans dj
  have k := zero_le_one.trans cp
  have left : h*D*(J-D) ≤ c*(J^2-D^2) := by
    have hd : h*D ≤ c*(J+D) := by
      calc
        _ ≤ D := mul_le_of_le_one_left dp hu
        _ ≤ J+D := le_add_of_nonneg_left q
        _ ≤ _ := le_mul_of_one_le_left (add_nonneg q dp) cp
    linarith only [mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr dj)]
  have aux := young (J:=J) cd dp ct
  linarith only [left, mul_le_mul_of_nonneg_left aux (mul_nonneg k hp),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p ct 2) k,
    mul_nonneg (show 0 ≤ 1+h*C by positivity) (sub_nonneg.mpr ct)]

lemma radial {C D X Y U V p q f g c h : ℝ} (dp : 0 ≤ D) (cd : D ≤ C)
    (ct : C ≤ (X+Y)/2) (dj : D ≤ (X-Y)/2)
    (cp : 1 ≤ c) (hp : 0 ≤ h) (hu : h ≤ 1)
    (ax : X+c*X^2 ≤ p) (ay : Y+c*Y^2 ≤ q)
    (af : f-g ≤ p-q) (du : 4*U = p+q-2*C) (dv : 4*V = f-g-2*D) :
    c*((1+h*C)*(C^2+D^2)-2*h*C*D^2) ≤ 2*((1+h*C)*U-h*D*V) := by
  apply (comparison dp cd ct dj cp hp hu).trans
  have pm : 0 ≤ 1+h*C-h*D := by linarith [mul_le_mul_of_nonneg_left cd hp]
  have p0 := dp.trans cd
  have pp : 0 ≤ 1+h*C+h*D := by positivity
  linarith only [mul_le_mul_of_nonneg_left ax pm, mul_le_mul_of_nonneg_left ay pp,
    mul_le_mul_of_nonneg_left af (mul_nonneg hp dp),
    congrArg (fun t : ℝ => (1+h*C)*t) du, congrArg (fun t : ℝ => h*D*t) dv]

lemma fractions {C D U V c h : ℝ} (dp : 0 ≤ D) (cd : D ≤ C) (hp : 0 ≤ h)
    (key : c*((1+h*C)*(C^2+D^2)-2*h*C*D^2) ≤ 2*((1+h*C)*U-h*D*V)) :
    0 ≤ ((U+V)-c*(C+D)^2/2)/(1+h*(C+D))
      + ((U-V)-c*(C-D)^2/2)/(1+h*(C-D)) := by
  have p := dp.trans cd
  have m := sub_nonneg.mpr cd
  have pos : 0 < 1+h*(C-D) := by positivity
  have pos' : 0 < 1+h*(C+D) := by positivity
  rw [div_add_div _ _ pos'.ne' pos.ne']
  exact div_nonneg (by linarith only [key]) (mul_pos pos' pos).le

end
end ErasedBinary

namespace ErasedBinary
noncomputable section
open Real
set_option maxHeartbeats 1800000

lemma Xpos {s x : ℝ} (hs : 1 < s) (xl : 0 ≤ x) (xu : x < 1) :
    0 ≤ X s x := by
  rw [coshx s xl xu, profile, sub_nonneg, le_div_iff₀ (cosh_pos _), one_mul]
  have h := angleP xl xu
  rw [Real.cosh_le_cosh, abs_of_nonneg h, abs_of_nonneg (mul_nonneg (by linarith) h)]
  exact le_mul_of_one_le_left h hs.le

lemma curvature {s x : ℝ} (hs : 1 < s) (xl : 0 ≤ x) (xu : x < 1) :
    ∃ f g, HasDerivAt (W s) f x ∧ HasDerivAt (Z s) g x ∧ 0 ≤ g ∧ g ≤ f := by
  have hp : H (-s) x ≤ H s x := by
    rw [repH s xl xu,repH (-s) xl xu]
    exact div_le_div_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (angleP xl xu))) (cosh_pos _).le
  have d := ddH s xl xu
  have d' := ddH (-s) xl xu
  rw [neg_sq] at d'
  have f := (d.add d').div_const 2
  have g := ((d.sub d').div_const 2).sub_const s
  have k := hasDerivAt_id' x
  have ha := (k.mul f).sub (dX s xl xu)
  have hb := (k.mul g).sub (dY s xl xu)
  refine ⟨_,_,ha,hb,?_⟩
  simp only [Pi.add_apply, Pi.sub_apply, one_mul, DX, DY]
  have c : 0 ≤ s^2-1 := by nlinarith
  have e := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp c) (sq_nonneg (1-x^2))) xl
  have a := mul_nonneg xl (div_nonneg (mul_nonneg c (show 0 ≤ H (-s) x from (exp_pos _).le))
    (sq_nonneg (1-x^2)))
  constructor <;> linarith only [e,a]

lemma Zpos {s x : ℝ} (hs : 1 < s) (xl : 0 ≤ x) (xu : x < 1) :
    0 ≤ Z s x := by
  have a : Z s 0 ≤ Z s x := by
    apply growth xl
    intro t ht
    obtain ⟨_,g,_,d,b,_⟩ := curvature hs ht.1 (ht.2.trans_lt xu)
    exact ⟨g,d,b⟩
  simpa [Z,Y,H] using a

lemma Zsub {s x y : ℝ} (hs : 1 < s) (yl : 0 ≤ y) (yx : y ≤ x) (xu : x < 1) :
    Z s x - Z s y ≤ W s x - W s y := by
  have a : W s y - Z s y ≤ W s x - Z s x := by
    apply growth (f:=fun t => W s t - Z s t) yx
    intro t ht
    obtain ⟨f,g,df,dg,_,b⟩ := curvature hs (yl.trans ht.1) (ht.2.trans_lt xu)
    exact ⟨_,df.sub dg,sub_nonneg.mpr b⟩
  linarith only [a]

lemma increasing {s x y : ℝ} (hs : 1 < s) (yl : 0 < y) (yx : y ≤ x) (xu : x < 1) :
    Q s y ≤ Q s x ∧ Q s x - Q s y ≤ P s x - P s y := by
  constructor
  · apply growth yx
    intro t ht
    have a := yl.trans_le ht.1
    exact ⟨_,dQ s a (ht.2.trans_lt xu),div_nonneg (Zpos hs a.le (ht.2.trans_lt xu)) (sq_nonneg _)⟩
  have a : P s y - Q s y ≤ P s x - Q s x := by
    apply growth (f:=fun t => P s t - Q s t) yx
    intro t ht
    have a := yl.trans_le ht.1
    have b := ht.2.trans_lt xu
    refine ⟨_,(dP s a b).sub (dQ s a b),sub_nonneg.mpr (div_le_div_of_nonneg_right ?_ (sq_nonneg _))⟩
    simpa [W,Z,X,Y,H] using Zsub hs (le_refl 0) a.le b
  linarith only [a]

end
end ErasedBinary

namespace ErasedBinary
noncomputable section
set_option maxHeartbeats 1600000

def evenPart (s d x y : ℝ) := d*(P s x + P s y)/2
def oddPart (s d x y : ℝ) := d*(Q s x - Q s y)/2

lemma ordering {s d x y : ℝ} (hs : 1 < s) (yl : 0 < y) (yx : y ≤ x) (xu : x < 1)
    (pd : 0 < d) (bal : d*(x+y)=2*x*y) :
    0 ≤ oddPart s d x y ∧ oddPart s d x y ≤ evenPart s d x y ∧
    evenPart s d x y ≤ (X s x + X s y)/2 ∧ oddPart s d x y ≤ (X s x - X s y)/2 := by
  obtain ⟨l,k⟩ := increasing hs yl yx xu
  have xl := yl.trans_le yx
  have yp : 0 ≤ P s y := div_nonneg (Xpos hs yl.le (yx.trans_lt xu)) yl.le
  have cmp : P s y ≤ P s x := by linarith only [l,k]
  have xp := yp.trans cmp
  have xd : d ≤ x := by
    apply le_of_mul_le_mul_right _ (show 0 < x+y by positivity)
    nlinarith only [bal,mul_le_mul_of_nonneg_left yx xl.le]
  have dy : y ≤ d := by
    apply le_of_mul_le_mul_right _ (show 0 < x+y by positivity)
    nlinarith only [bal,mul_le_mul_of_nonneg_left yx yl.le]
  have Xx : X s x = x*P s x := (mul_div_cancel₀ _ xl.ne').symm
  have Xy : X s y = y*P s y := (mul_div_cancel₀ _ yl.ne').symm
  have asc : X s y ≤ X s x := by
    rw [Xx,Xy]
    exact mul_le_mul yx cmp yp xl.le
  unfold oddPart evenPart
  refine ⟨by exact div_nonneg (mul_nonneg pd.le (sub_nonneg.mpr l)) (by norm_num),?_,?_,?_⟩
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [k,yp]) pd.le) (by norm_num)
  · apply le_of_mul_le_mul_left _ (show 0 < x+y by positivity)
    linarith only [mul_nonneg (sub_nonneg.mpr yx) (sub_nonneg.mpr asc),
      congrArg (fun t : ℝ => t*(P s x+P s y)) bal,
      congrArg (fun t : ℝ => y*t) Xx,congrArg (fun t : ℝ => x*t) Xy]
  rw [Xx,Xy]
  linarith only [mul_le_mul_of_nonneg_left k pd.le,mul_le_mul_of_nonneg_right xd xp,
    mul_le_mul_of_nonneg_right dy yp]

def radialEven (s d x y : ℝ) := evenPart s d x y + (W s x + W s y)/2
def radialOdd (s d x y : ℝ) := oddPart s d x y + (Z s x - Z s y)/2

lemma marginal {s d x y h : ℝ} (hs : 1 < s) (hu : s < 2) (yl : 0 < y) (yx : y ≤ x)
    (xu : x < 1) (pd : 0 < d) (bal : d*(x+y)=2*x*y)
    (hc : 1 ≤ coeff s) (hp : 0 ≤ h) (hb : h ≤ 1) :
    let C := evenPart s d x y
    let D := oddPart s d x y
    let U := radialEven s d x y / 2 - C
    let V := radialOdd s d x y / 2 - D
    0 ≤ C+D ∧ 0 ≤ C-D ∧
    0 ≤ (U+V-coeff s*(C+D)^2/2)/(1+h*(C+D)) +
        (U-V-coeff s*(C-D)^2/2)/(1+h*(C-D)) := by
  obtain ⟨a,b,c,e⟩ := ordering hs yl yx xu pd bal
  dsimp only
  refine ⟨add_nonneg (a.trans b) a,sub_nonneg.mpr b,fractions a b hp ?_⟩
  apply radial a b c e hc hp hb (jeffreys_binary_even_radial_bound s x hs hu (yl.trans_le yx).le xu)
    (jeffreys_binary_even_radial_bound s y hs hu yl.le (yx.trans_lt xu)) (Zsub hs yl.le yx xu)
  · unfold radialEven; ring
  · unfold radialOdd; ring

end
end ErasedBinary

namespace ErasedBinary
noncomputable section
open Real
set_option maxHeartbeats 1600000

def scale (b t : ℝ) := sqrt ((b-1)/(b-t))

lemma scale_pos {b t : ℝ} (bp : 1 < b) (ht : t ≤ 1) :
    0 < scale b t ∧ scale b t ≤ 1 := by
  have u := sub_pos.mpr bp
  have v := sub_pos.mpr (ht.trans_lt bp)
  unfold scale
  exact ⟨by positivity,Real.sqrt_le_one.mpr ((div_le_one v).mpr (by linarith))⟩

lemma dscale {b t : ℝ} (bp : 1 < b) (ht : t ≤ 1) :
    HasDerivAt (scale b) (scale b t/(2*(b-t))) t := by
  have u := sub_pos.mpr bp
  have v := sub_pos.mpr (ht.trans_lt bp)
  have f := (hasDerivAt_const t (b-1)).div ((hasDerivAt_id' t).const_sub b) v.ne'
  have p : 0 < (b-1)/(b-t) := by positivity
  convert f.sqrt p.ne' using 1 <;> try rfl
  unfold scale
  simp only [Pi.div_apply]
  have e := sqrt_pos_of_pos p
  field_simp
  rw [Real.sq_sqrt p.le]
  field_simp
  <;> ring

def ratio (d m r : ℝ) := r*d/(1+r*m)

lemma dratio {r d m : ℝ} (pd : 0 < r*d) (den : 0 < 1+r*m) :
    HasDerivAt (ratio d m) (ratio d m r ^ 2 / (r*(r*d))) r := by
  have nr : r ≠ 0 := left_ne_zero_of_mul pd.ne'
  have nd : d ≠ 0 := right_ne_zero_of_mul pd.ne'
  have a := hasDerivAt_id' r
  convert (a.mul_const d).div ((a.mul_const m).const_add 1) den.ne' using 1 <;> try rfl
  unfold ratio
  field_simp
  ring

def ev (s d m r : ℝ) := evenPart s (r*d) (ratio d m r) (ratio d (-m) r)
def od (s d m r : ℝ) := oddPart s (r*d) (ratio d m r) (ratio d (-m) r)

lemma de {s r d m : ℝ} (pd : 0 < r*d) (l : 0 < 1+r*m) (u : 0 < 1+r*(-m))
    (xl : 0 < ratio d m r) (xu : ratio d m r < 1)
    (yl : 0 < ratio d (-m) r) (yu : ratio d (-m) r < 1) :
    HasDerivAt (ev s d m) (radialEven s (r*d) (ratio d m r) (ratio d (-m) r)/r) r := by
  have dx := (dP s xl xu).comp r (dratio pd l)
  have dy := (dP s yl yu).comp r (dratio pd u)
  have nr : r ≠ 0 := left_ne_zero_of_mul pd.ne'
  have nd : d ≠ 0 := right_ne_zero_of_mul pd.ne'
  convert (((hasDerivAt_id' r).mul_const d).mul (dx.add dy)).div_const 2 using 1 <;> try rfl
  simp only [Pi.add_apply,Function.comp_apply,radialEven,evenPart]
  field_simp

lemma do' {s r d m : ℝ} (pd : 0 < r*d) (l : 0 < 1+r*m) (u : 0 < 1+r*(-m))
    (xl : 0 < ratio d m r) (xu : ratio d m r < 1)
    (yl : 0 < ratio d (-m) r) (yu : ratio d (-m) r < 1) :
    HasDerivAt (od s d m) (radialOdd s (r*d) (ratio d m r) (ratio d (-m) r)/r) r := by
  have dx := (dQ s xl xu).comp r (dratio pd l)
  have dy := (dQ s yl yu).comp r (dratio pd u)
  have nr : r ≠ 0 := left_ne_zero_of_mul pd.ne'
  have nd : d ≠ 0 := right_ne_zero_of_mul pd.ne'
  convert (((hasDerivAt_id' r).mul_const d).mul (dx.sub dy)).div_const 2 using 1 <;> try rfl
  simp only [Pi.sub_apply,Function.comp_apply,radialOdd,oddPart]
  field_simp

end
end ErasedBinary

namespace ErasedBinary
noncomputable section
open Real
set_option maxHeartbeats 1600000

lemma pathComparison {s d m b t : ℝ} (hs : 1 < s) (hu : s < 2) (pd : 0 < d)
    (nm : m ≤ 0) (lt : d < 1+m) (bp : 1 < b) (hc : b ≤ coeff s)
    (tp : 0 < t) (tu : t ≤ 1) :
    comparisonOn (coeff s) b ((ev s d m + od s d m) ∘ scale b)
      ((ev s d m - od s d m) ∘ scale b) t := by
  let r := scale b t
  let x := ratio d m r
  let y := ratio d (-m) r
  have bt := sub_pos.mpr (tu.trans_lt bp)
  have ⟨pr,ru⟩ : 0 < r ∧ r ≤ 1 := scale_pos bp tu
  have rp : 0 < r := pr
  have rd := mul_pos pr pd
  have l : r*d < 1+r*m := by linarith only [mul_lt_mul_of_pos_left lt pr,ru]
  have l' := rd.trans l
  have cmp : 1+r*m ≤ 1+r*(-m) := by linarith [mul_nonpos_of_nonneg_of_nonpos pr.le nm]
  have u := l'.trans_le cmp
  have yp : 0 < y := div_pos rd u
  have yx : y ≤ x := div_le_div_of_nonneg_left rd.le l' cmp
  have xp := yp.trans_le yx
  have xu : x < 1 := (div_lt_one l').mpr l
  have yu := yx.trans_lt xu
  have bal : r*d*(x+y)=2*x*y := by
    have ul : 0 < 1-r*m := by linarith
    unfold x y ratio
    rw [mul_neg, ← sub_eq_add_neg]
    field_simp
    ring
  have a := de (s:=s) rd l' u xp xu yp yu
  have e := do' (s:=s) rd l' u xp xu yp yu
  have ds := dscale bp tu
  have cost := marginal hs hu yp yx xu rd bal (bp.le.trans hc) tp.le tu
  let F := radialEven s (r*d) x y
  let G := radialOdd s (r*d) x y
  refine ⟨F+G,F-G,?_,?_,cost.1,cost.2.1,?_⟩
  · have eq : (F+G)/(2*(b-t)) = (F/r+G/r)*(r/(2*(b-t))) := by
      field_simp
    rw [eq]
    exact (a.add e).comp t ds
  · have eq : (F-G)/(2*(b-t)) = (F/r-G/r)*(r/(2*(b-t))) := by
      field_simp
    rw [eq]
    exact (a.sub e).comp t ds
  change 0 ≤ ((F+G)/2-(evenPart s (r*d) x y+oddPart s (r*d) x y)-_)/_ +
    ((F-G)/2-(evenPart s (r*d) x y-oddPart s (r*d) x y)-_)/_
  rw [show ∀ c d : ℝ, (F+G)/2-(c+d) = F/2-c+(G/2-d) by intros; ring,
      show ∀ c d : ℝ, (F-G)/2-(c-d) = F/2-c-(G/2-d) by intros; ring]
  exact cost.2.2

def sumLog (s d m h r : ℝ) :=
  log (1+h*(ev s d m r+od s d m r))+log (1+h*(ev s d m r-od s d m r))

lemma pathResult {s d m b h : ℝ} (hs : 1 < s) (hu : s < 2) (pd : 0 < d)
    (nm : m ≤ 0) (lt : d < 1+m) (bp : 1 < b) (hc : b ≤ coeff s)
    (hp : 0 < h) (ht : h ≤ 1) :
    sumLog s d m h (scale b h) ≤ h*((b-1)/(b-h))*sumLog s d m 1 1 := by
  have key := jeffreys_critical_path_contraction bp hc hp ht _ _
    (fun t mt => pathComparison hs hu pd nm lt bp hc (hp.trans_le mt.1) mt.2)
  have k : scale b 1 = 1 := by simp [scale, (sub_pos.mpr bp).ne']
  simpa only [Function.comp_apply,Pi.add_apply,Pi.sub_apply,k,sumLog,one_mul] using key

end
end ErasedBinary

namespace ErasedBinary
noncomputable section
open Real
set_option maxHeartbeats 1700000

def pair (p a b : ℝ) := ((1+a)/2)^p * ((1+b)/2)^(1-p) +
  ((1-a)/2)^p * ((1-b)/2)^(1-p)
def loss (p h a b : ℝ) := log (1-h+h*pair p a b) + log (1-h+h*pair p b a)

lemma repPow (p : ℝ) {u v : ℝ} (up : 0 < u) (vp : 0 < v) :
    (u*v)^p = u^p*v^p := Real.mul_rpow up.le vp.le

lemma factor (p : ℝ) {u v : ℝ} (up : 0 < u) (l : -u < v) (r : v < u) :
    ((u+v)/2)^p * ((u-v)/2)^(1-p) = u/2 * H (2*p-1) (v/u) := by
  have a : 0 < 1+v/u := by linarith [(lt_div_iff₀ up).mpr (show (-1:ℝ)*u < v by linarith)]
  have b : 0 < 1-v/u := sub_pos.mpr ((div_lt_one up).mpr r)
  have c : 0 < u/2 := by positivity
  rw [show (u+v)/2 = u/2*(1+v/u) by field_simp,
      show (u-v)/2 = u/2*(1-v/u) by field_simp,repPow p c a,repPow (1-p) c b]
  rw [mul_mul_mul_comm,← rpow_add c,show p+(1-p)=1 by ring,Real.rpow_one,H,
    show (2*p-1+1)/2=p by ring,show (1-(2*p-1))/2=1-p by ring,
    rpow_def_of_pos a,rpow_def_of_pos b,← exp_add,mul_comm (log _),mul_comm (log _)]

lemma swapH (s x : ℝ) : H s (-x) = H (-s) x := by
  unfold H
  rw [← sub_eq_add_neg,sub_neg_eq_add]
  congr 1
  ring

lemma forward {d m r : ℝ} (p : ℝ) (rd : 0 < r*d) (a : r*d < 1+r*m)
    (b : r*d < 1+r*(-m)) :
    pair p (r*(m+d)) (r*(m-d)) = 1+ev (2*p-1) d m r+od (2*p-1) d m r ∧
    pair p (r*(m-d)) (r*(m+d)) = 1+ev (2*p-1) d m r-od (2*p-1) d m r := by
  let s := 2*p-1
  let x := ratio d m r
  let y := ratio d (-m) r
  have l := rd.trans a
  have u := rd.trans b
  have f := factor p l (v:=r*d) (by linarith) a
  have g := factor p u (v:=r*d) (by linarith) b
  have f' := factor p l (v:=-(r*d)) (by linarith) (by linarith)
  have g' := factor p u (v:=-(r*d)) (by linarith) (by linarith)
  rw [neg_div,swapH,sub_neg_eq_add,← sub_eq_add_neg] at f' g'
  have xx : r*d/x = 1+r*m := div_div_cancel₀ rd.ne'
  have yy : r*d/y = 1+r*(-m) := div_div_cancel₀ rd.ne'
  have ax : (1+r*m)*x=r*d := mul_div_cancel₀ _ l.ne'
  have ay : (1+r*(-m))*y=r*d := mul_div_cancel₀ _ u.ne'
  change _ = 1+evenPart s (r*d) x y + oddPart s (r*d) x y ∧
         _ = 1+evenPart s (r*d) x y - oddPart s (r*d) x y
  simp only [pair,show 1+r*(m+d)=1+r*m+r*d by ring,show 1+r*(m-d)=1+r*m-r*d by ring,
    show 1-r*(m+d)=1+r*(-m)-r*d by ring,show 1-r*(m-d)=1+r*(-m)+r*d by ring,f,g,f',g']
  change (1+r*m)/2*H s x+(1+r*(-m))/2*H (-s) y = _ ∧
    (1+r*m)/2*H (-s) x+(1+r*(-m))/2*H s y = _
  simp only [evenPart,oddPart,P,Q,mul_add,mul_sub,← mul_div_assoc]
  simp only [mul_div_right_comm (r*d),xx,yy,X,Y]
  constructor <;> linarith only [congrArg (fun v => s*v) ax,congrArg (fun v => s*v) ay]

end
end ErasedBinary

namespace ErasedBinary
noncomputable section
open Real
set_option maxHeartbeats 2200000

lemma atScale {d m r : ℝ} (p h : ℝ) (pd : 0 < d) (nm : m ≤ 0) (lt : d < 1+m)
    (rp : 0 < r) (ru : r ≤ 1) :
    loss p h (r*(m+d)) (r*(m-d)) = sumLog (2*p-1) d m h r := by
  have a : r*d < 1+r*m := by linarith only [mul_lt_mul_of_pos_left lt rp,ru]
  have b : r*d < 1+r*(-m) := by linarith [mul_nonpos_of_nonneg_of_nonpos rp.le nm]
  obtain ⟨f,g⟩ := forward p (mul_pos rp pd) a b
  rw [loss,f,g,sumLog]
  congr 2 <;> ring

lemma endpoint {d m p h r : ℝ} (pd : 0 < d) (nm : m ≤ 0) (lt : d < 1+m)
    (hp : 1 < p) (hs : 2*p-1 < 2) (hl : 0 < h) (hu : h < 1)
    (rp : 0 < r) (ru : r < 1) (crit : (1-h*r^2)/(1-r^2) ≤ coeff (2*p-1)) :
    loss p h (r*(m+d)) (r*(m-d)) ≤ h*r^2*loss p 1 (m+d) (m-d) := by
  let b := (1-h*r^2)/(1-r^2)
  have e : 0 < 1-r^2 := by nlinarith
  have bp : 1 < b := (one_lt_div e).mpr (by nlinarith [mul_pos (sub_pos.mpr hu) (sq_pos_of_pos rp)])
  have bt := sub_pos.mpr (hu.trans bp)
  have ratio_eq : (b-1)/(b-h)=r^2 := by
    apply (div_eq_iff bt.ne').mpr
    unfold b
    field_simp
    ring
  have sc : scale b h = r := by rw [scale,ratio_eq,Real.sqrt_sq rp.le]
  have key := pathResult (s:=2*p-1) (by linarith) hs pd nm lt bp crit hl hu.le
  rw [sc,ratio_eq] at key
  have k := atScale p 1 pd nm lt (show (0:ℝ)<1 by norm_num) le_rfl
  rw [one_mul,one_mul] at k
  rw [atScale p h pd nm lt rp ru.le,k]
  exact key

lemma negLoss (p h a b : ℝ) : loss p h (-a) (-b) = loss p h a b := by
  simp only [loss,pair,← sub_eq_add_neg,sub_neg_eq_add]
  ring_nf
  <;> congr 2 <;> ring

lemma flipLoss (p h a b : ℝ) : loss p h b a = loss p h a b := add_comm _ _

lemma general {p h r : ℝ} (hp : 1 < p) (hs : 2*p-1 < 2) (hl : 0 < h) (hu : h < 1)
    (rp : 0 < r) (ru : r < 1) (crit : (1-h*r^2)/(1-r^2) ≤ coeff (2*p-1))
    (a b : ℝ) (al : -1 < a) (au : a < 1) (bl : -1 < b) (bu : b < 1) (ne : a ≠ b) :
    loss p h (r*a) (r*b) ≤ h*r^2*loss p 1 a b := by
  have sorted (x y : ℝ) (lt : y < x) (l : -1 < y) (u : x < 1) :
      loss p h (r*x) (r*y) ≤ h*r^2*loss p 1 x y := by
    rcases le_total (x+y) 0 with c|c
    · have k := endpoint (d:=(x-y)/2) (m:=(x+y)/2) (by linarith) (by linarith)
        (by linarith) hp hs hl hu rp ru crit
      rwa [show (x+y)/2+(x-y)/2=x by ring,show (x+y)/2-(x-y)/2=y by ring] at k
    have k := endpoint (d:=(x-y)/2) (m:=-(x+y)/2) (by linarith) (by linarith)
        (by linarith) hp hs hl hu rp ru crit
    rwa [show -(x+y)/2+(x-y)/2= -y by ring,show -(x+y)/2-(x-y)/2= -x by ring,
      mul_neg,mul_neg,negLoss,negLoss,flipLoss,flipLoss p 1] at k
  rcases lt_or_gt_of_ne ne with lt|gt
  · rw [flipLoss,flipLoss p 1]
    exact sorted b a lt al bu
  exact sorted a b gt bl au

end
end ErasedBinary

theorem jeffreys_erased_binary_power_contraction (p h r : ℝ)
    (hp : 1 < p) (hl : 0 < h) (hu : h < 1) (rp : 0 < r) (ru : r < 1)
    (hc : 3*(1-h)*((2*p-1)^2-1)*r^2 ≤ 2*(3-(2*p-1)^2)*(1-r^2))
    (a b : ℝ) (al : -1 < a) (au : a < 1) (bl : -1 < b) (bu : b < 1) (ne : a ≠ b) :
    let S := fun x y : ℝ => ((1+x)/2)^p * ((1+y)/2)^(1-p) +
      ((1-x)/2)^p * ((1-y)/2)^(1-p)
    Real.log (1-h+h*S (r*a) (r*b)) + Real.log (1-h+h*S (r*b) (r*a)) ≤
      h*r^2*(Real.log (S a b)+Real.log (S b a)) := by
  have k : 0 < (2*p-1)^2-1 := by nlinarith
  have t : 0 < 1-r^2 := by nlinarith
  have l : 0 < 1-h := by linarith
  have u : 2*p-1 < 2 := by
    have e := lt_of_lt_of_le (show 0 < 3*(1-h)*((2*p-1)^2-1)*r^2 by positivity) hc
    have f := pos_of_mul_pos_left e t.le
    nlinarith
  have g : (1-h*r^2)/(1-r^2) ≤ ErasedBinary.coeff (2*p-1) := by
    unfold ErasedBinary.coeff
    rw [div_le_div_iff₀ t (by positivity)]
    linarith only [hc]
  have e := ErasedBinary.general hp u hl hu rp ru g a b al au bl bu ne
  simpa only [ErasedBinary.loss,ErasedBinary.pair,sub_self,zero_add,one_mul] using e
