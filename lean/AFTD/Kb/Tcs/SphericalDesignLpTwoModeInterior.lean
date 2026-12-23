import AFTD.Prelude
import AFTD.Kb.Tcs.Op4252BandDiagonalEstimate
import AFTD.Kb.Tcs.Op4252TwoModeParameters
import AFTD.Kb.Tcs.SphericalDesignLpTwoModeSignTest
import AFTD.Kb.Tcs.SphericalDesignLpFourMomentTest
import AFTD.Kb.Tcs.SphericalZonalTailEnergy
import AFTD.Kb.Tcs.SphericalDesignLpValues
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.Op4252MonicZonalProducts
import AFTD.Kb.Tcs.Op4252MiddleMoments
import AFTD.Kb.Tcs.Op4252CompactQuadrature
import AFTD.Kb.Tcs.SphericalDesignLpTwoZeroRule
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# spherical_design_lp_two_mode_interior

Topic: combinatorics   Node: 654e7d4240a2

Provenance: original. Related work: OP-4252, IN-2617. Below the threshold of Hexagon 2612.00434v1, Theorem 1. The scaling here has strength divided by dimension tending to zero, outside the positive limiting ratio in arXiv:2612.00830.

For each real ε>0, for all sufficiently large natural n and all natural d with n²≤(2−ε)d and d≤n²−2, there is a real coefficient sequence f on the natural numbers with f_0=1, f_k≥0 for 1≤k≤2n, f_(2n+1)=f_(2n+2)=0 and f_(2n+3),f_(2n+4) both strictly negative. The truncated zonal series F=spherical_zonal_series d (2n+4) f satisfies F(z)≥0 for |z|≤1 and F(1) is a greatest element of spherical_design_lp_values d (2n), with unrestricted test degree.
-/

namespace BandRule
noncomputable section
open EvenZonal CompactRule
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

lemma approxD {n d : ℕ} (hd : 5≤d) (hn : 4≤n) (hb : n^2 ≤ 2*d) :
    |(R d (2*n+4)-2*R d (n+1)) - (n:ℝ)^2/d| ≤ 200*(1/(n:ℝ)) := by
  have d5 : (5:ℝ) ≤ d := by exact_mod_cast hd
  have n4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have db : (n:ℝ)^2 ≤ 2*d := by exact_mod_cast hb
  have dp : (0:ℝ)<d := by linarith
  have np : (0:ℝ)<n := by linarith
  let U := ((n:ℝ)+2)*(2*n+3)/(d+4*n+4)
  let V := (n:ℝ)*(n+1)/(d+2*n-2)
  have ub : U ≤ 10 := by
    unfold U
    rw [div_le_iff₀ (by positivity)]
    linarith
  have vb : V ≤ 4 := by
    unfold V
    rw [div_le_iff₀ (by linarith)]
    linarith
  have up : 0 ≤ U := by unfold U; positivity
  have vp : 0 ≤ V := div_nonneg (by positivity) (by linarith)
  have eq : (R d (2*n+4)-2*R d (n+1)) - (n:ℝ)^2/d =
      (6*n+6 - (4*n+4)*U + (2*n-2)*V)/d := by
    unfold R U V
    push_cast
    field_simp (disch := (first | positivity | linarith))
    ring
  have y : |6*(n:ℝ)+6 - (4*n+4)*U + (2*n-2)*V| ≤ 100*n := by
    rw [abs_le]
    constructor <;> linarith only [n4,up,vp,
      mul_le_mul_of_nonneg_left ub (show (0:ℝ)≤4*n+4 by positivity),
      mul_le_mul_of_nonneg_left vb (show (0:ℝ)≤2*n-2 by linarith),
      mul_nonneg (show (0:ℝ)≤4*n+4 by positivity) up,
      mul_nonneg (show (0:ℝ)≤2*n-2 by linarith) vp]
  rw [eq,abs_div,abs_of_pos dp]
  apply (div_le_div_of_nonneg_right y dp.le).trans
  field_simp
  linarith

lemma smallY {n d : ℕ} (hd : 5≤d) (hn : 4≤n) (hb : n^2 ≤ 2*d) :
    0 ≤ Y d n ∧ Y d n ≤ 4*(1/(n:ℝ)) := by
  have d5 : (5:ℝ) ≤ d := by exact_mod_cast hd
  have n4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have db : (n:ℝ)^2 ≤ 2*d := by exact_mod_cast hb
  have dp : 0 < (d:ℝ)-1 := by linarith
  have np : (0:ℝ)<n := by linarith
  unfold Y
  refine ⟨div_nonneg (mul_nonneg np.le (by linarith)) (mul_nonneg dp.le (by linarith)),?_⟩
  apply le_trans (b:=(n:ℝ)/(d-1))
  · rw [div_le_div_iff₀ (mul_pos dp (by linarith)) dp]
    linarith only [mul_nonneg np.le dp.le]
  rw [← mul_div_assoc,div_le_div_iff₀ dp np]
  linarith

lemma params {A B D v b f u p t q H Y z ρ δ : ℝ}
    (dp : 0<δ) (du : δ ≤ 1/1024) (hp : 0<H) (hu : 1000000*H ≤ δ)
    (ap : 1/2 ≤ A) (au : A ≤ 1) (ab : A+B=1)
    (bp : 0≤B) (bu : B ≤ 8*H) (vp : 0≤v) (vu : v ≤ 8*H)
    (b0 : 0≤b) (b1 : b ≤ 8*H) (fp : 0≤f) (fu : f ≤ 8*H) (up : 0≤u) (uu : u ≤ 8*H)
    (rl : 1≤ρ) (ru : ρ≤2) (da : |D-ρ| ≤ 200*H) (yp : 0≤Y) (yu : Y≤4*H)
    (pp : 0<p) (pa : p<A) (tl : H/2 ≤ t) (tu : 1000000*t ≤ δ)
    (zp : 0<z) (ze : z*(A+t+(p+t)*Y)=p+t)
    (first : (D-u+B*p-A*t)*p=(1-t)*(A*(p+t)-t*p))
    (second : (D-b+B*p-A*t)*q+b*f=(1-t)*(D-b-u)*p+v*p^2)
    (tsq : t^2 ≤ 64*H) :
    H ≤ 8*z ∧ t*(z*A-p)+z*A*(p+t)*Y ≤ 2048*H ∧
      |p/z-1/ρ| ≤ δ ∧ |q/z-1/ρ| ≤ δ := by
  have tp : 0<t := by linarith
  have U : p+t≤2 := by linarith
  have T : 0 < p+t := by linarith
  have m : A+t+(p+t)*Y ≤ 4 := by linarith [mul_le_mul_of_nonneg_right U yp]
  have Z : p+t≤4*z := by linarith only [ze,mul_le_mul_of_nonneg_left m zp.le]
  have Zh : H≤8*z := by linarith
  have Za : z*A≤p+t := by linarith only [ze,mul_pos zp tp,mul_nonneg zp.le (mul_nonneg T.le yp)]
  refine ⟨Zh,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_right Za (mul_nonneg T.le yp)
    have g := mul_le_mul (pow_le_pow_left₀ T.le U 2) yu yp (by norm_num)
    linarith only [tsq,h,g,mul_le_mul_of_nonneg_left Za tp.le,hp]
  let r := δ/1000000
  have rp : 0<r := by unfold r; positivity
  have h : H≤r := by unfold r; linarith
  have l : t≤r := by unfold r; linarith
  have w := (abs_le.mp da)
  have y : |(A+t+(p+t)*Y)-1| ≤ 20*r := by
    rw [abs_le]
    constructor <;> linarith only [ab,bp,bu,h,l,rp,tp,mul_nonneg T.le yp,
      mul_le_mul_of_nonneg_right U yp,yu]
  have pz : p≤4*z := by linarith
  have at0 : 0≤A*t := mul_nonneg (by linarith) tp.le
  have at1 : A*t≤r := (mul_le_of_le_one_left tp.le au).trans l
  have Bp : B*p≤8*r := by
    linarith only [mul_le_of_le_one_right bp (pa.le.trans au),bu,h]
  have c : |ρ-(D-u+B*p-A*t)| ≤ 220*r := by
    rw [abs_le]
    constructor <;> linarith only [w,h,up,uu,Bp,mul_nonneg bp pp.le,at0,at1,rp]
  have d : |(1-t)*(A*(p+t)-t*p)-(p+t)| ≤ 20*r*(p+t) := by
    have m1 : (1-t)*t*p ≤ r*(p+t) := by
      linarith only [mul_le_mul_of_nonneg_right l pp.le,mul_pos rp tp,
        mul_nonneg (sq_nonneg t) pp.le]
    have d1 : -10*r≤(1-t)*A-1 := by linarith only [at1,ab,bu,h,rp]
    have d2 : (1-t)*A-1≤0 := by linarith only [au,at0]
    rw [abs_le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_right d1 T.le,mul_le_mul_of_nonneg_right d2 T.le,
      mul_pos rp T,m1,show 0≤(1-t)*t*p by
        exact mul_nonneg (mul_nonneg (by linarith) tp.le) pp.le]
  have rho : |ρ*p-z| ≤ 1000*r*z := by
    have i := abs_le.mp c
    have j := abs_le.mp y
    rw [abs_le]
    constructor <;> linarith only [first,ze,abs_le.mp d,
      mul_le_mul_of_nonneg_right i.1 pp.le,mul_le_mul_of_nonneg_right i.2 pp.le,
      mul_le_mul_of_nonneg_right j.1 zp.le,mul_le_mul_of_nonneg_right j.2 zp.le,
      mul_le_mul_of_nonneg_left pz rp.le,mul_le_mul_of_nonneg_left Z rp.le,mul_pos rp zp]
  have po : |p/z-1/ρ| ≤ 1000*r := by
    have rr : 0<ρ := by linarith
    rw [div_sub_div _ _ zp.ne' rr.ne',abs_div,abs_of_pos (mul_pos zp rr),
      div_le_iff₀ (mul_pos zp rr),mul_one,mul_comm p]
    linarith only [rho,mul_le_mul_of_nonneg_left rl (mul_pos rp zp).le]
  have E : 1/2≤D-b+B*p-A*t := by
    linarith only [w,rl,hu,tu,du,b1,at1,mul_nonneg bp pp.le,h,show r≤1/1000 by unfold r; linarith]
  have R : 0≤D-b-u ∧ D-b-u≤3 := by
    constructor <;> linarith only [w,rl,ru,b1,uu,b0,up,du,hu,hp]
  have c2 : |(1-t)*(D-b-u)+v*p-(D-b+B*p-A*t)| ≤ 30*r := by
    have vl := mul_le_of_le_one_right vp (pa.le.trans au)
    rw [abs_le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left R.2 tp.le,
      mul_nonneg tp.le R.1,Bp,mul_nonneg bp pp.le,up,uu,vl,vu,mul_nonneg vp pp.le,
      at0,at1,h,l,rp]
  have small : b*f≤512*r*z := by
    have i : b≤8*r := by linarith
    have j : f≤64*z := by linarith
    linarith only [mul_le_mul i j fp (by positivity)]
  have eq : |(D-b+B*p-A*t)*(q-p)| ≤ 640*r*z := by
    obtain ⟨i,j⟩ := abs_le.mp c2
    rw [abs_le]
    constructor <;> linarith only [second,small,mul_nonneg b0 fp,
      mul_le_mul_of_nonneg_right i pp.le,mul_le_mul_of_nonneg_right j pp.le,
      mul_le_mul_of_nonneg_left pz rp.le,mul_pos rp zp]
  have diff : |q/z-p/z| ≤ 1280*r := by
    rw [← sub_div,abs_div,abs_of_pos zp,div_le_iff₀ zp]
    rw [abs_mul,abs_of_nonneg (show 0≤D-b+B*p-A*t by linarith only [E])] at eq
    linarith only [eq,mul_le_mul_of_nonneg_right E (abs_nonneg (q-p))]
  constructor <;> linarith only [diff,po,abs_sub_le (q/z) (p/z) (1/ρ),
    show δ=1000000*r by unfold r; ring,rp]

lemma premise {n d : ℕ} (hd : 5≤d) (hn : 4≤n) (hb : n^2 ≤ 2*d) (hi : d≤n^2-2)
    {p t q D z ρ δ : ℝ} (dp : 0<δ) (du : δ ≤ 1/1024)
    (hu : 1000000*(1/(n:ℝ)) ≤ δ) (tu : 1000000*t ≤ δ)
    (hr : ρ = (n:ℝ)^2/d) (rl : 1≤ρ) (ru : ρ≤2)
    (pp : 0<p) (pa : p<A d n) (tl : B d (n+1)<t) (tsq : t^2 ≤ 64/(n:ℝ))
    (zp : 0<z) (ze : z*(A d n+t+(p+t)*Y d n)=p+t)
    (D0 : D = R d (2*n+4)-2*R d (n+1))
    (q0 : q = A d n*(p+t)-t*p-b d (n+1))
    (first : (D-b d (2*n+3)+B d n*p-A d n*t)*p=(1-t)*(q+b d (n+1)))
    (second : (D-b d (n+1)+B d n*p-A d n*t)*q+b d (n+1)*b d (n+2) =
      (1-t)*(D-b d (n+1)-b d (2*n+3))*p+b d n*p^2) :
    1/(n:ℝ) ≤ 8*z ∧ t*(z*A d n-p)+z*A d n*(p+t)*Y d n ≤ 2048/n ∧
      |p/z-1/ρ| ≤ δ ∧ |q/z-1/ρ| ≤ δ := by
  have n4 : (4:ℝ)≤n := by exact_mod_cast hn
  have d5 : (5:ℝ)≤d := by exact_mod_cast hd
  have db : (d:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast (show d ≤ n^2 by omega)
  have np : 0<(n:ℝ) := by linarith
  have tl' : 1/(n:ℝ)/2 ≤ t := by
    apply le_trans _ tl.le
    unfold B
    push_cast
    rw [div_div,div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith
  have bo (i : ℕ) (h : i≤3*n) : 0≤b d i ∧ b d i≤8*(1/n) := by
    obtain ⟨p,q,r,_⟩ := bsmall hd hn hb i h
    exact ⟨p,(q.trans r).trans_eq (by ring)⟩
  obtain ⟨v0,v1⟩ := bo n (by omega)
  obtain ⟨b0,b1⟩ := bo (n+1) (by omega)
  obtain ⟨f0,f1⟩ := bo (n+2) (by omega)
  obtain ⟨u0,u1⟩ := bo (2*n+3) (by omega)
  obtain ⟨_,vB,bu,ap,au⟩ := bsmall hd hn hb n (by omega)
  obtain ⟨yl,yu⟩ := smallY hd hn hb
  rw [q0,sub_add_cancel] at first
  rw [show (2048:ℝ)/n=2048*(1/n) by ring]
  exact params dp du (by positivity) hu ap au (splitA hd n) (v0.trans vB)
    (bu.trans_eq (by ring)) v0 v1 b0 b1 f0 f1 u0 u1 rl ru
    (by rw [D0,hr]; exact approxD hd hn hb) yl yu pp pa tl' tu zp ze first second
    (tsq.trans_eq (by ring))

lemma support64 {d n : ℕ} (hd : 5 ≤ d) (hn : 4 ≤ n) (hb : n^2 ≤ 2*d)
    {x t v : ℝ} (ht : t^2 ≤ 64/(n:ℝ)) (hv : |v| * (h d n/mass d n) ≤ 2)
    (root : P d (n+1) x + t*P d n x + v*ker d n x = 0) : x^2 ≤ 512/n := by
  by_contra! hx
  obtain ⟨np,g,k⟩ := growth hd hn hb hx n le_rfl
  have a : |x| * |P d n x| ≤ 2*(|t| * |P d n x|+|v| * |ker d n x|) := by
    apply g.trans
    rw [show P d (n+1) x = -(t*P d n x + v*ker d n x) by linarith,abs_neg,
        ← abs_mul,← abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
  have p : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have b' : x^2 ≤ 2*|x| * |t|+128/n := by
    apply le_of_mul_le_mul_right _ np
    rw [← sq_abs x,show 128/(n:ℝ) = 4*(32/n) by ring]
    have l := mul_le_mul_of_nonneg_right hv (show 0 ≤ (32/(n:ℝ))*|P d n x| by positivity)
    linarith only [l,mul_le_mul_of_nonneg_left k (abs_nonneg v),
      mul_le_mul_of_nonneg_left a (abs_nonneg x)]
  nlinarith [sq_abs x,sq_abs t,sq_nonneg (|x| - 2*|t|),
    show 512/(n:ℝ) = 4*(128/n) by ring,show 128/(n:ℝ) = 2*(64/n) by ring]

end
end BandRule

namespace BandRule
noncomputable section
open EvenZonal CompactRule Finset
set_option maxHeartbeats 3300000
set_option maxRecDepth 4800
variable {ι : Type} [Fintype ι]

lemma scale {d n : ℕ} (hd : 5 ≤ d)
    {p t v α z : ℝ} (vl : v*(h d n/mass d n)=p+t)
    (hv : v*(1-α*K d n)=α*(h d (n+1)+t*h d n)) (ze : z=α*(h d n^2/mass d n)) :
    z*(A d n+t+(p+t)*Y d n)=p+t := by
  have mp := mpos hd n
  have hp := hpos hd n
  rw [kernel_mass hd,h] at hv
  rw [ze,← vl]
  linear_combination (-h d n/mass d n)*hv

lemma square (w x : ι → ℝ) {d n : ℕ} (hd : 5≤d)
    {p t v α z : ℝ} (vl : v*(h d n/mass d n)=p+t)
    (ze : z=α*(h d n^2/mass d n))
    (last : W w x d n (n+1) = G d α n (n+1) + (v*h d n-t*mass d n))
    (sq : W w x d (n+1) (n+1) = -t * W w x d n (n+1) + v*α*h d (n+1)*K d n)
    (pay : t*(z*A d n-p)+z*A d n*(p+t)*Y d n ≤ 2048/n) :
    W w x d (n+1) (n+1) ≤ (2048/n)*mass d n := by
  have mp := mpos hd n
  have hp := hpos hd n
  apply le_trans _ (mul_le_mul_of_nonneg_right pay mp.le)
  apply le_of_eq
  rw [sq,last,G,if_neg (by omega : n≠n+1),h,kernel_mass hd,ze,← vl,
    show p=v*(h d n/mass d n)-t by linarith only [vl]]
  field_simp
  <;> ring

lemma center (w x : ι → ℝ) (hw : ∀ l, 0 ≤ w l) {d n m : ℕ} (hd : 5≤d)
    (hn : 1000000 ≤ n) (hb : n^2≤2*d) (hm : m≤n) {δ α z p q ρ : ℝ}
    (dp : 0<δ) (se : 1000000*m*(1/(n:ℝ)) ≤ δ)
    (small : (2048/(n:ℝ))^3 ≤ (δ/2*(1/n/8))^2)
    (zp : 0<z) (zl : 1/(n:ℝ)≤8*z) (ze : z=α*(h d n^2/mass d n))
    (base : ∀ i≤n, ∀ j≤n, W w x d i j = G d α i j)
    (pa : |p/z-1/ρ| ≤ δ) (qa : |q/z-1/ρ| ≤ δ)
    (m1 : μ w x α d (2*n+1)=p*mass d n) (m2 : μ w x α d (2*n+2)=q*mass d n)
    (dec : ∀ s ≤ n, W w x d (n+s) (n+s) ≤ (2048/(n:ℝ))^s*mass d n) :
    ∀ s, 1≤ s → s≤ m → |CompactRule.M w x α d n (n+s)/(z*mass d n) -
        (if s≤2 then 1/ρ else 1)| ≤ δ := by
  intro s hs su
  have np : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have nn : 0 < (n:ℝ) := by linarith
  have mp := mpos hd n
  have hp := hpos hd n
  by_cases c : s≤2
  · rw [if_pos c,firstTwo w x α hd base n (n+s) (by omega) (by omega) (by omega),
      if_neg (by omega : n≠n+s),zero_add,show n+(n+s)=2*n+s by omega]
    rcases (show s=1 ∨ s=2 by omega) with rfl|rfl
    · rwa [m1,mul_div_mul_right _ _ mp.ne']
    · rwa [m2,mul_div_mul_right _ _ mp.ne']
  rw [if_neg c]
  have upper : (2048/(n:ℝ))^s ≤ (δ/2*z)^2 := by
    apply le_trans (pow_le_pow_of_le_one (by positivity)
      ((div_le_iff₀ nn).mpr (by linarith) : 2048/(n:ℝ) ≤ 1) (by omega : 3≤ s))
    exact small.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith only [zl]) (by positivity)) 2)
  have w0 : |W w x d n (n+s)/(z*mass d n)| ≤ δ/2 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < z*mass d n),div_le_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    apply (CS w x hw d n (n+s)).trans
    apply (mul_le_mul (show W w x d n n ≤ mass d n by simpa using dec 0 (by omega))
      (dec s (by omega)) (sum_nonneg (fun l _ => mul_nonneg (hw _) (mul_self_nonneg _))) mp.le).trans
    linarith only [mul_le_mul_of_nonneg_right upper (sq_nonneg (mass d n))]
  have e : CompactRule.M w x α d n (n+s)/(z*mass d n) =
      W w x d n (n+s)/(z*mass d n) + h d (n+s)/h d n := by
    unfold CompactRule.M
    have ap : 0<α := pos_of_mul_pos_left (ze ▸ zp : 0 < α*(h d n^2/mass d n)) (by positivity)
    rw [ze]
    field_simp
    <;> ring
  obtain ⟨l,u⟩ := hclose hd (by omega : 4 ≤ n) hb s (by omega)
  have ss : s*(8/(n:ℝ)) ≤ δ/2 := by
    have r : (s:ℝ) ≤ m := by exact_mod_cast su
    rw [show (8:ℝ)/n=8*(1/n) by ring]
    linarith only [se,mul_le_mul_of_nonneg_right r (show 0≤1/(n:ℝ) by positivity),dp]
  rw [e,abs_le]
  obtain ⟨cl,cu⟩ := abs_le.mp w0
  constructor <;> linarith
end
end BandRule

namespace BandRule
open EvenZonal CompactRule Finset Filter Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

lemma small_tail (L : ℕ) (lp : 0<L) : ∀ᶠ n : ℕ in atTop, ∀ d, 5 ≤ d → d ≤ n^2+2 →
    ∀ z : ℝ, 1/(n:ℝ)≤8*z → (8192/(n:ℝ))^(2*n+n/L) ≤ (atom d n z)^2/10 := by
  let C := 8192*(4*Real.exp 1)
  have c1 : 1 ≤ C := by unfold C; linarith [Real.add_one_le_exp 1]
  have cp : 0 < C := by linarith
  let V := 8192*C^(4*L)
  have q0 : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ))
  have t0 (c : ℝ) : Tendsto (fun n : ℕ => c*(1/(n:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using q0.const_mul c
  filter_upwards [eventually_ge_atTop 1000000,eventually_ge_atTop (3*L),
    (t0 (V^3)).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/640)),
    (t0 V).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hn hn3 h3 h1
  intro d hd hu z hz
  let m := n/L
  have m3 : 3≤ m := (Nat.le_div_iff_mul_le lp).mpr hn3
  have ml : 2*n ≤ 4*L*m := by
    have g : n < L*(m+1) := Nat.lt_mul_div_succ _ lp
    have v := Nat.mul_le_mul_left L m3
    rw [mul_add,mul_one] at g
    rw [mul_assoc]
    omega
  have mp := mpos hd n
  have hp := hpos hd n
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have dp := dimension_bound hd (by omega : 4 ≤ n) hu
  have ep : 0 < h d n^2 / mass d n := by positivity
  have eq : (8192/(n:ℝ))^(2*n)*((4*Real.exp 1*n)^n)^2 = C^(2*n) := by
    rw [← pow_mul,mul_comm n 2,← mul_pow]
    rw [show 8192/(n:ℝ)*(4*Real.exp 1*n) = C by unfold C; field_simp]
  have powle : (8192/(n:ℝ)*C^(4*L))^m ≤ z^2/10 := by
    rw [show 8192/(n:ℝ)*C^(4*L)=V*(1/n) by unfold V; ring]
    apply (pow_le_pow_of_le_one (by unfold V; positivity) h1.le m3).trans
    have p := pow_le_pow_left₀ (by positivity) hz 2
    linarith only [p,mul_le_mul_of_nonneg_right h3.le (sq_nonneg (1/(n:ℝ)))]
  unfold atom
  rw [div_pow z,div_right_comm,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (8192/(n:ℝ))^(2*n+m)*((4*Real.exp 1*n)^n)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ep.le dp 2) (by positivity)
    _ = (8192/(n:ℝ))^m*C^(2*n) := by
      rw [pow_add,← eq]; ring
    _ ≤ (8192/(n:ℝ)*C^(4*L))^m := by
      rw [mul_pow (8192/(n:ℝ)) (C^(4*L)),← pow_mul C]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ c1 ml) (by positivity)
    _ ≤ _ := powle
lemma beyond {j : ℕ}  {d n : ℕ} (jm : j<n) (hd : 5 ≤ d) (hn : 1000000 ≤ n) (hb : n^2 ≤ 2*d)
    {α : ℝ} (ha : 0 < α) (small : (8192/(n:ℝ))^(2*n+j) ≤ α^2/10)
    {x : ℝ} (hx : x^2 ≤ 512/(n:ℝ)) :
    ∀ k, 2*n+j < k → |spherical_zonal_term d k x| ≤ α := by
  let m := 2*n+j
  have np : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  have xu : x^2 ≤ 1/2 := hx.trans ((div_le_iff₀ p).mpr (by linarith))
  have x1 : |x| < 1 := by nlinarith [sq_abs x]
  have e := (tiny hd hn hb hx m (by unfold m; omega)).trans small
  have f := tiny hd hn hb hx (m+1) (by unfold m; omega)
  have r : 8192/(n:ℝ) ≤ 1 := (div_le_iff₀ p).mpr (by linarith)
  rw [pow_succ] at f
  have g := f.trans ((mul_le_of_le_one_right (by positivity : 0 ≤ (8192/(n:ℝ))^m) r).trans small)
  apply (spherical_zonal_tail_energy d (by omega) x x1 α ha).2 m
  let y := spherical_zonal_term d m x
  let z := spherical_zonal_term d (m+1) x
  have b : (x*z)^2 ≤ α^2/10 := by rw [mul_pow]; exact (mul_le_of_le_one_left (sq_nonneg _) (by linarith : x^2 ≤ 1)).trans g
  change (1-x^2)*z^2 + (y-x*z)^2 ≤ (1-x^2)*α^2
  change y^2 ≤ α^2/10 at e
  change z^2 ≤ α^2/10 at g
  linarith [mul_le_mul_of_nonneg_right xu (sq_nonneg α),sq_nonneg (y+x*z),sq_nonneg (x*z)]

lemma late (n d m : ℕ) (hd : 5≤d) (hn : 1000000 ≤ n) (hb : n^2 ≤ 2*d)
    (hm : m<n) (w x : Fin (n+1) → ℝ) (wp : ∀ i, 0≤w i) (α : ℝ) (ap : 0<α)
    (base : ∀ i≤n, ∀ j≤n, W w x d i j = G d α i j)
    (nodes : ∀ l, w l ≠ 0 → x l ^ 2 ≤ 512/n)
    (small : (8192/(n:ℝ))^(2*n+m) ≤ α^2/10)
    (k : ℕ) (hk : 2*n+m<k) : 0 ≤ MonicOrder.moment w x α d k := by
  have s : ∑ l, w l = 1-α := by
    simpa only [W,pzero hd,one_mul,mul_one,G,if_true,mass,h] using base 0 (by omega) 0 (by omega)
  have e : ∑ l, w l * (-α) ≤ ∑ l, w l * spherical_zonal_term d k (x l) := by
    apply sum_le_sum
    intro l hl
    by_cases h : w l = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_left (abs_le.mp (BandRule.beyond hm hd hn hb ap small (nodes l h) k hk)).1 (wp l)
  rw [← sum_mul,s] at e
  unfold MonicOrder.moment
  nlinarith
end
end BandRule

namespace BandRule
open EvenZonal CompactRule Finset Filter Topology
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 5600

lemma thresholds {δ : ℝ} (dp : 0<δ) (du : δ ≤ 1/1024) :
    ∀ᶠ n : ℕ in atTop, 1000000≤n ∧
      1000000*(1/(n:ℝ))≤δ ∧ (∀ t : ℝ, t^2 ≤ 64/(n:ℝ) → 1000000*t ≤ δ) ∧
      (2048/(n:ℝ))^3 ≤ (δ/2*(1/n/8))^2 ∧
      ∃ m : ℕ, m<n ∧ 1000000*m*(1/(n:ℝ)) ≤ δ ∧
      ∀ d, 5 ≤ d → d ≤ n^2+2 → ∀ z : ℝ, 1/(n:ℝ)≤8*z →
        (8192/(n:ℝ))^(2*n+m) ≤ (atom d n z)^2/10 := by
  obtain ⟨L,hL⟩ := exists_nat_gt (1000000/δ)
  have cut := (div_lt_iff₀ dp).mp hL
  have L2 : 1<L := by
    by_contra! h
    have l : (L:ℝ)≤1 := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right l dp.le]
  have lp : 0<L := by omega
  have q0 : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ))
  have t0 (c : ℝ) : Tendsto (fun n : ℕ => c*(1/(n:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using q0.const_mul c
  filter_upwards [eventually_ge_atTop 1000000,small_tail L lp,
    (t0 1000000).eventually (gt_mem_nhds dp),
    (t0 (1000000^2*64)).eventually (gt_mem_nhds (show 0<δ^2 by positivity)),
    (t0 (2048^3)).eventually (gt_mem_nhds (show 0<(δ/16)^2 by positivity))]
      with n hn small dn d1 d2
  have nn : 0<n := by omega
  have np : (0:ℝ)<n := by exact_mod_cast nn
  refine ⟨hn,dn.le,?_,?_,n/L,Nat.div_lt_self nn L2,?_,small⟩
  · intro t ht
    apply le_of_sq_le_sq _ dp.le
    rw [show (64:ℝ)/n=64*(1/n) by ring] at ht
    linarith only [ht,d1]
  · rw [show (2048:ℝ)/n=2048*(1/n) by ring]
    linarith only [mul_le_mul_of_nonneg_right d2.le (sq_nonneg (1/(n:ℝ)))]
  · have u : (L:ℝ)*↑(n/L)≤n := by exact_mod_cast Nat.mul_div_le n L
    rw [← mul_div_assoc, mul_one, div_le_iff₀ np]
    linarith only [mul_le_mul_of_nonneg_right cut.le (Nat.cast_nonneg (α:=ℝ) (n/L)),
      mul_le_mul_of_nonneg_left u dp.le]

lemma high (n d m : ℕ) (hd : 5≤d) (hn : 1000000 ≤ n) (hb : n^2 ≤ 2*d)
    (hi : d ≤ n^2-2) (hm : m<n) {ρ δ : ℝ} (hr : ρ = (n:ℝ)^2/d)
    (rl : 1≤ρ) (ru : ρ≤2) (dp : 0<δ) (du : δ≤1/1024)
    (gap : 1024*δ ≤ min ((2-ρ)/4) (1/15))
    (dn : 1000000*(1/(n:ℝ))≤δ) (dt : ∀ t : ℝ, t^2 ≤ 64/(n:ℝ) → 1000000*t ≤ δ)
    (ds : (2048/(n:ℝ))^3 ≤ (δ/2*(1/n/8))^2) (dm : 1000000*m*(1/(n:ℝ)) ≤ δ)
    (tail : ∀ z : ℝ, 1/(n:ℝ)≤8*z → (8192/(n:ℝ))^(2*n+m) ≤ (atom d n z)^2/10)
    {p t q D v α : ℝ} (w x : Fin (n+1) → ℝ) (wp : ∀ i, 0≤w i)
    (pp : 0<p) (pa : p<A d n) (tl : B d (n+1)<t) (tsq : t^2 ≤ 64/(n:ℝ))
    (ap : 0<α) (vp : 0<v) (vl : v*(h d n/mass d n)=p+t)
    (hv : v*(1-α*K d n)=α*(h d (n+1)+t*h d n))
    (D0 : D = R d (2*n+4)-2*R d (n+1))
    (q0 : q = A d n*(p+t)-t*p-b d (n+1))
    (first : (D-b d (2*n+3)+B d n*p-A d n*t)*p=(1-t)*(q+b d (n+1)))
    (second : (D-b d (n+1)+B d n*p-A d n*t)*q+b d (n+1)*b d (n+2) =
      (1-t)*(D-b d (n+1)-b d (2*n+3))*p+b d n*p^2)
    (base : ∀ i≤n, ∀ j≤n, W w x d i j = G d α i j)
    (last : W w x d n (n+1) = G d α n (n+1) + (v*h d n-t*mass d n))
    (sq : W w x d (n+1) (n+1) = -t * W w x d n (n+1) + v*α*h d (n+1)*K d n)
    (root : ∀ l, w l ≠ 0 → P d (n+1) (x l)+t*P d n (x l)+v*ker d n (x l)=0)
    (m1 : μ w x α d (2*n+1)=p*mass d n) (m2 : μ w x α d (2*n+2)=q*mass d n) :
    ∀ k, 2*n+4<k → 0 ≤ MonicOrder.moment w x α d k := by
  have n4 : 4≤n := by omega
  have mp := mpos hd n
  have hp := hpos hd n
  let z := α*(h d n^2/mass d n)
  have zp : 0<z := by unfold z; positivity
  have ze := BandRule.scale hd vl hv (show z=α*(h d n^2/mass d n) from rfl)
  obtain ⟨zl,pay,pz,qz⟩ := premise hd n4 hb hi dp du dn (dt _ tsq) hr rl ru pp pa tl tsq zp ze D0 q0 first second
  have y : |v| *(h d n/mass d n) ≤ 2 := by
    rw [abs_of_pos vp,vl]
    linarith only [pa,(bsmall hd n4 hb n (by omega)).2.2.2.2,dt _ tsq,du]
  have nodes := fun i h => support64 hd n4 hb tsq y (root i h)
  have one := square w x hd vl (show z=α*(h d n^2/mass d n) from rfl) last sq pay
  have b : W w x d n n ≤ mass d n := by
    rw [base n le_rfl n le_rfl,G,if_pos rfl]
    exact sub_le_self _ (by positivity)
  have dec := square_decay w x wp hd hn hb nodes b one
  have cf := center w x wp hd hn hb hm.le dp dm ds zp zl rfl base pz qz m1 m2 dec
  intro k hk
  by_cases h : k≤2*n+m
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show 2*n ≤ k by omega)
    have a := op4252_band_diagonal_estimate w x α hd n4 hb hm.le hr rl ru dp du dn dm base
      (mul_pos zp mp) cf s (by omega) (by omega)
    have u : 0 ≤ μ w x α d (2*n+s)/(z*mass d n) := by linarith only [gap,a]
    have hμ := (le_div_iff₀ (mul_pos zp mp)).mp u
    rw [zero_mul] at hμ
    rw [MonicOrder.convertμ hd] at hμ
    exact nonneg_of_mul_nonneg_right hμ (hpos hd _)
  have e : atom d n z = α := by unfold atom z; field_simp
  exact late n d m hd hn hb hm w x wp α ap base nodes (by rw [← e]; exact tail z zl) k (by omega)
end
end BandRule

open EvenZonal CompactRule MonicOrder Finset Filter Topology
set_option maxHeartbeats 4800000
set_option maxRecDepth 6400

theorem spherical_design_lp_two_mode_interior (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, (n:ℝ)^2 ≤ (2-ε)*d → d ≤ n^2-2 →
      ∃ f : ℕ → ℝ, f 0 = 1 ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ 2*n → 0 ≤ f k) ∧
        f (2*n+1) = 0 ∧ f (2*n+2) = 0 ∧ f (2*n+3) < 0 ∧ f (2*n+4) < 0 ∧
        (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d (2*n+4) f z) ∧
        IsGreatest (spherical_design_lp_values d (2*n))
          (spherical_zonal_series d (2*n+4) f 1) := by
  let δ := min (ε/4096) (1/15360)
  have dp : 0<δ := by unfold δ; positivity
  have du : δ≤1/1024 := by unfold δ; exact (min_le_right _ _).trans (by norm_num)
  filter_upwards [BandRule.thresholds dp du] with n H
  obtain ⟨hn',dn,dt,ds,m,hm,dm,tail⟩ := H
  intro d hband hu
  have hn : 4≤n := by omega
  have hb : n^2 ≤ 2*d := by
    have h : (n:ℝ)^2 ≤ 2*d := by linarith only [hband,mul_nonneg he.le (Nat.cast_nonneg d)]
    exact_mod_cast h
  have hd : 8≤d := by nlinarith
  have h5 : 5≤d := by omega
  have nd : (0:ℝ)<d := by exact_mod_cast (by omega : 0<d)
  let ρ := (n:ℝ)^2/d
  have rl : 1≤ρ := (le_div_iff₀ nd).mpr (by rw [one_mul]; exact_mod_cast (show d≤n^2 by omega))
  have rh : ρ≤2-ε := (div_le_iff₀ nd).mpr hband
  have ru : ρ≤2 := by linarith
  have gap : 1024*δ ≤ min ((2-ρ)/4) (1/15) := by
    unfold δ
    exact le_min (by linarith [min_le_left (ε/4096) (1/15360)])
      (by linarith [min_le_right (ε/4096) (1/15360)])
  obtain ⟨p,t,r,pp,pa,tp,tu,tb,rp,tl,tc,qp,first,second,eq,ep,up,gp⟩ :=
    op4252_two_mode_parameters hd hn hb hu
  have tsq := (tc (by omega)).2
  let D := R d (2*n+4)-2*R d (n+1)
  let q := A d n*(p+t)-t*p-b d (n+1)
  let L := (p+t)*B d n
  let u := b d (n+1)+L-t
  let e := D+2*L+t^2+2*t*r-1-r
  have D0 : D = R d (2*n+4)-2*R d (n+1) := rfl
  have q0 : q = A d n*(p+t)-t*p-b d (n+1) := rfl
  have mp := mpos h5 n
  have hp := hpos h5 n
  have hn1 := hpos h5 (n+1)
  have kp : 0 ≤ K d n := sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (mpos h5 i).le)
  let v := (p+t)*mass d n/h d n
  have vp : 0 < v := by unfold v; positivity
  have vl : v*(h d n/mass d n) = p+t := by unfold v; field_simp
  let Z := h d (n+1)+t*h d n+v*K d n
  have zp : 0 < Z := by unfold Z; positivity
  let α := v/Z
  have ap : 0 < α := div_pos vp zp
  have small : α*K d (n+1) < 1 := by
    rw [K,sum_range_succ]
    change v/Z * (K d n+h d n^2/mass d n) < 1
    rw [div_mul_eq_mul_div,div_lt_iff₀ zp,one_mul,mul_add]
    have e : v*(h d n^2/mass d n) = (p+t)*h d n := by
      linear_combination h d n * vl
    unfold Z
    rw [h,e]
    linarith [mul_lt_mul_of_pos_right pa hp]
  have hv : v*(1-α*K d n) = α*(h d (n+1)+t*h d n) := by
    unfold α
    field_simp
    unfold Z
    ring
  obtain ⟨w,x,wp,base,last,roots,sq⟩ := rule (n:=n) h5 α t v ap.le small hv
  have rr := last n le_rfl
  rw [if_pos rfl] at rr
  obtain ⟨low,lows⟩ := exactLow w x α h5 base
  obtain ⟨m1,m2,m3,m4⟩ := finite_moments h5 hn w x α vl base rr roots D0 q0 first second
  have nodes := fun i hi => inside h5 hn pp pa tp tu vp vl (roots i hi)
  have conv (k : ℕ) : μ w x α d k = h d k * moment w x α d k := convertμ h5 k
  rw [conv,h,one_mul] at low
  have zero (k : ℕ) (z : μ w x α d k = 0) : moment w x α d k = 0 := by
    rw [conv] at z
    exact (mul_eq_zero.mp z).resolve_left (hpos h5 _).ne'
  have ml := fun k hk hl => zero k (lows k hk hl)
  have z3 := zero _ m3
  have z4 := zero _ m4
  have l1 : 0 < moment w x α d (2*n+1) := by
    apply pos_of_mul_pos_right _ (hpos h5 (2*n+1)).le
    rw [← conv,m1]; positivity
  have l2 : 0 < moment w x α d (2*n+2) := by
    apply pos_of_mul_pos_right _ (hpos h5 (2*n+2)).le
    rw [← conv,m2]; positivity
  let F := fun z => (e+1+r-r*z-z^2)*nodal d n t v z ^ 2
  have Fp (z : ℝ) (hz : |z| ≤ 1) : 0 ≤ F z := by
    have za := abs_le.mp hz
    have z2 : z^2 ≤ 1 := by nlinarith
    exact mul_nonneg (by nlinarith [mul_le_mul_of_nonneg_left za.2 rp] :
      0 ≤ e+1+r-r*z-z^2) (sq_nonneg _)
  have F1 : 0 < F 1 := by
    have h : nodal d n t v 1 = Z := by
      rw [nodal,pone h5,pone h5]
      have c : CompactRule.ker d n 1 = K d n := by
        unfold CompactRule.ker K
        apply sum_congr rfl
        intro i _
        rw [pone h5]; ring
      rw [c]
    unfold F
    rw [h,show e+1+r-r*1-1^2=e by ring]
    positivity
  have F0 (i : Fin (n+1)) (hi : w i≠0) : F (x i)=0 := by
    simp only [F,nodal,roots i hi,zero_pow (by decide : 2≠0),mul_zero]
  have rep := primal h5 (by omega : 2 ≤ n) vp pp tp (show coeff d v n = p+t from vl)
    D0 (show L=(p+t)*B d n from rfl) (show u=b d (n+1)+L-t from rfl)
    (show e=D+2*L+t^2+2*t*r-1-r from rfl) rfl eq tb rp ep gp up
  obtain ⟨f,f0,fp,f1,f2,f3,f4,fz,contact,fv⟩ :=
    MonicOrder.normalize h5 ap low ml z3 z4 (show 0 < 2*t+r by positivity)
      (F:=F) rep Fp F1 F0
  have small (k : ℕ) (hk : 2*n<k) (hu : k ≤ 2*n+4) : 0 ≤ moment w x α d k := by
    rcases (by omega : k=2*n+1 ∨ k=2*n+2 ∨ k=2*n+3 ∨ k=2*n+4) with rfl|rfl|rfl|rfl
    · exact l1.le
    · exact l2.le
    · exact z3.ge
    · exact z4.ge
  have mh := BandRule.high n d m h5 hn' hb hu hm rfl rl ru dp du gap dn dt ds dm
    (tail d h5 (by omega)) w x wp pp pa tl tsq ap vp vl hv D0 q0 first second base rr sq roots m1 m2
  refine ⟨f,f0,fp,f1,f2,f3,f4,fz,?_⟩
  constructor
  · refine ⟨2*n+4,f,f0,?_,fz,rfl⟩
    intro k hk hu
    rcases (by omega : k=2*n+1 ∨ k=2*n+2 ∨ k=2*n+3 ∨ k=2*n+4) with rfl|rfl|rfl|rfl
    · exact f1.le
    · exact f2.le
    · exact f3.le
    · exact f4.le
  · rintro _ ⟨j,g,g0,gt,gz,rfl⟩
    apply le_of_mul_le_mul_left _ ap
    rw [fv]
    exact MonicOrder.upper h5 wp nodes low ml
      (fun k hk _ => if h : k ≤ 2*n+4 then small k hk h else mh k (by omega)) g g0 gt gz
