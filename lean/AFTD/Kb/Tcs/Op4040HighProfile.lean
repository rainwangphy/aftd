import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040LogMixtureMidpoint
import AFTD.Kb.Tcs.Op4040InverseProductMidpoint
import AFTD.Kb.Tcs.Op4040AlternatingMidpoint
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Delta

/-!
# op4040_high_profile

Topic: combinatorics   Node: 88166d43b748

Provenance: helper lemma. OP-4040, IN-2560. Mixed radial midpoint route related to arXiv:2612.17520 and arXiv:2612.00830. For background on the continued fraction see https://www.mdpi.com/2227-7390/10/20/3903 Example 2.

For positive P and b there exists a function R on the positive ray with values in [0,1] solving x(1+x)R′ = P+b−(P+(P+1/2)x)R−b(1+x)R². There is a primitive L of bR(x)/x such that for any positive h with derivative ((1+h)/h)^p h/(h+p) on the positive ray, exp(−2L(h)) at pairwise arithmetic means of positive inputs gives a positive semidefinite matrix of every finite size.
-/

set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

namespace PositiveFraction
open Matrix Finset MidpointProduct

def Rep (f : ℝ → ℝ) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (B : Matrix J I ℝ) (x : I → ℝ),
    ∀ t : ℝ, 0 < t → ∃ y : I → ℝ, x = y + t • (Bᵀ *ᵥ (B *ᵥ y)) ∧ f t = x ⬝ᵥ y

lemma one : Rep (fun _ => 1) := by
  refine ⟨Unit, Unit, inferInstance, inferInstance, 0, fun _ => 1, fun t _ => ⟨fun _ => 1, ?_⟩⟩
  simp [dotProduct]

lemma step {f : ℝ → ℝ} (hf : Rep f) (d : ℝ) (hd : 0 ≤ d)
    (pf : ∀ t : ℝ, 0 < t → 0 ≤ f t) :
    Rep (fun t => (1+d*t*f t)⁻¹) := by
  obtain ⟨I,J,iI,iJ,B,x,h⟩ := hf
  let b := Real.sqrt d
  have eb : b^2 = d := Real.sq_sqrt hd
  let C : Matrix I (Option J) ℝ := Matrix.of (fun i j =>
    match j with
    | none => b*x i
    | some j => B j i)
  let e : Option J → ℝ := fun j => j.elim 1 (fun _ => 0)
  refine ⟨Option J,I,inferInstance,iI,C,e,fun t ht => ?_⟩
  obtain ⟨y,hy,ey⟩ := h t ht
  let r := (1+d*t*f t)⁻¹
  let v : Option J → ℝ := fun j => j.elim r (fun j => -t*b*r*(B *ᵥ y) j)
  have cv : C *ᵥ v = (b*r) • y := by
    funext i
    have xi := congrFun hy i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at xi
    change (∑ j, C i j * v j) = b*r*y i
    rw [Fintype.sum_option]
    change b*x i*r + (∑ j, B j i * (-t*b*r*(B *ᵥ y) j)) = _
    rw [xi]
    have z : ∑ j, B j i * (-t*b*r*(B *ᵥ y) j) = -t*b*r*(Bᵀ *ᵥ (B *ᵥ y)) i := by
      simp only [mulVec,dotProduct,transpose_apply,mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [z]; ring
  refine ⟨v, ?_, ?_⟩
  · rw [cv,mulVec_smul]
    funext j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    cases j with
    | none =>
      have ce : (Cᵀ *ᵥ y) none = b*f t := by
        change (∑ i, b*x i*y i) = _
        rw [ey,dotProduct,mul_sum]
        exact sum_congr rfl fun i _ => by ring
      rw [ce]
      change 1 = r + t*(b*r*(b*f t))
      have hr : (1+d*t*f t)*r = 1 := mul_inv_cancel₀ (by have := pf t ht; positivity)
      rw [←eb] at hr
      linarith only [hr]
    | some j =>
      change 0 = -t*b*r*(B *ᵥ y) j + t*(b*r*(B *ᵥ y) j)
      ring
  · rw [dotProduct,Fintype.sum_option]
    simp [v,e,r]

lemma good {f : ℝ → ℝ} (hf : Rep f) : Good f := by
  classical
  obtain ⟨I,J,iI,iJ,B,x,h⟩ := hf
  let A := Bᵀ * B
  have ha : A.PosSemidef := by simpa [A] using posSemidef_conjTranspose_mul_self B
  let u : I → I → ℝ := fun i => ⇑(ha.1.eigenvectorBasis i)
  let c := ha.1.eigenvalues
  have hc (i) : 0 ≤ c i := ha.eigenvalues_nonneg i
  have ev (i) : A *ᵥ u i = c i • u i := ha.1.mulVec_eigenvectorBasis i
  have g (i) : Good (fun t : ℝ => (1+c i*t)⁻¹) := by
    rcases (hc i).eq_or_lt with e|e
    · simpa [←e] using Good.const 1 zero_le_one
    · exact Good.recip 1 (c i) zero_le_one e
  refine Good.resp (Good.sum (fun i t => (u i ⬝ᵥ x)^2*(1+c i*t)⁻¹)
    (fun i => (Good.const _ (sq_nonneg _)).mul (g i)) univ) ?_
  intro t ht
  obtain ⟨y,hy,ey⟩ := h t ht
  rw [ey]
  have exp : ∑ i, (u i ⬝ᵥ x)*(u i ⬝ᵥ y) = x ⬝ᵥ y := by
    have q := ha.1.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial] at q
    simpa only [u,dotProduct,mul_comm] using q
  rw [←exp]
  refine sum_congr rfl fun i _ => ?_
  have rel : u i ⬝ᵥ x = (1+c i*t)*(u i ⬝ᵥ y) := by
    have e : u i ⬝ᵥ (Bᵀ *ᵥ (B *ᵥ y)) = (A *ᵥ u i) ⬝ᵥ y := by
      rw [mulVec_mulVec,dotProduct_mulVec,←mulVec_transpose,Matrix.transpose_mul,transpose_transpose]
    rw [hy,dotProduct_add,dotProduct_smul,e,ev,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    ring
  have : 0 < 1+c i*t := by have := hc i; positivity
  rw [rel]
  field_simp
end PositiveFraction

set_option maxHeartbeats 2500000
set_option maxRecDepth 4000
namespace PositiveFraction
open Filter Topology

structure Param where
  A : ℝ
  B : ℝ
  C : ℝ
  E : ℝ
  pa : 0 ≤ A
  pe : 0 ≤ E
  ec : E ≤ C
  ca : C ≤ A+E
  lo : 0 ≤ B+C
  hi : B+C ≤ A+E+1

namespace Param
noncomputable section
variable (s : Param)

def d := (s.B+s.C)/(s.A+s.E+1)
lemma dp : 0 ≤ s.d := div_nonneg s.lo (by linarith [s.pa,s.pe])
lemma du : s.d ≤ 1 := (div_le_one (by linarith [s.pa,s.pe] : 0 < s.A+s.E+1)).mpr s.hi
lemma de : (s.A+s.E+1)*s.d = s.B+s.C := by
  unfold d
  exact mul_div_cancel₀ _ (by linarith [s.pa,s.pe])

def shift : Param where
  A := s.A+s.E+1
  B := 1-s.B
  C := s.A*s.d
  E := 0
  pa := by linarith [s.pa,s.pe]
  pe := le_rfl
  ec := mul_nonneg s.pa s.dp
  ca := by linarith [mul_le_of_le_one_right s.pa s.du,s.pe]
  lo := by nlinarith [s.de,s.ec,mul_le_of_le_one_right s.pe s.du,s.du]
  hi := by nlinarith [s.de,s.ca,mul_nonneg s.pe s.dp,s.dp]

def F (x r : ℝ) := s.A - (s.A-s.E+s.B*x)*r - (s.E+s.C*x)*r^2
def R (s : Param) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun x => (1+s.d*x*s.shift.R n x)⁻¹
termination_by n => n

lemma bounds (n : ℕ) (x : ℝ) (hx : 0 < x) : (1+x)⁻¹ ≤ s.R n x ∧ s.R n x ≤ 1 := by
  induction n generalizing s with
  | zero => rw [R]; exact ⟨inv_le_one_of_one_le₀ (by linarith), le_rfl⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih s.shift
    have ps := s.dp
    have pa := lt_of_lt_of_le (by positivity) a
    rw [R]
    refine ⟨inv_anti₀ (by positivity) ?_,
      inv_le_one_of_one_le₀ (by simp; positivity)⟩
    exact add_le_add le_rfl ((mul_le_of_le_one_right (by positivity) b).trans
      (mul_le_of_le_one_left hx.le s.du))

lemma pos (n : ℕ) (x : ℝ) (hx : 0 < x) : 0 < s.R n x :=
  lt_of_lt_of_le (by positivity) (s.bounds n x hx).1

lemma rep (n : ℕ) : Rep (s.R n) := by
  induction n generalizing s with
  | zero => rw [R]; exact one
  | succ n ih =>
    rw [R]
    exact step (ih s.shift) _ s.dp fun t ht => (s.shift.pos n t ht).le

def q (x : ℝ) := 1-(1+x)⁻¹
lemma qp {x : ℝ} (hx : 0 < x) : 0 ≤ q x :=
  sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
lemma qu {x : ℝ} (hx : 0 < x) : q x < 1 :=
  sub_lt_self _ (by positivity)
lemma qmono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : q x ≤ q y :=
  sub_le_sub_left (inv_anti₀ (by positivity) (add_le_add_right h 1)) _

lemma delta (n m : ℕ) (x : ℝ) (hx : 0 < x) :
    |s.R n x-s.R (m+n) x| ≤ (s.R n x+s.R (m+n) x)*q x^n := by
  induction n generalizing s with
  | zero =>
    rw [R, Nat.add_zero,pow_zero,mul_one,abs_of_nonneg (sub_nonneg.mpr (s.bounds m x hx).2)]
    linarith [s.pos m x hx]
  | succ n ih =>
    let u := s.shift.R n x
    let v := s.shift.R (m+n) x
    let a := s.R (n+1) x
    let b := s.R (m+n+1) x
    have ha : 0 < a := s.pos _ _ hx
    have hb : 0 < b := s.pos _ _ hx
    have hu : 0 < u := s.shift.pos _ _ hx
    have hv : 0 < v := s.shift.pos _ _ hx
    have hd := s.dp
    have ea : a*(1+s.d*x*u) = 1 := by unfold a; rw [R]; exact inv_mul_cancel₀ (by change 1+s.d*x*u ≠ 0; positivity)
    have eb : b*(1+s.d*x*v) = 1 := by unfold b; rw [R]; exact inv_mul_cancel₀ (by change 1+s.d*x*v ≠ 0; positivity)
    change |a-b| ≤ (a+b)*q x^(n+1)
    have e : a-b = -(s.d*x*a*b)*(u-v) := by
      linear_combination b*ea - a*eb
    rw [e,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ s.d*x*a*b)]
    apply le_trans (mul_le_mul_of_nonneg_left (ih s.shift) (by positivity))
    change s.d*x*a*b*((u+v)*q x^n) ≤ _
    rw [show s.d*x*a*b*((u+v)*q x^n) = (b*(1-a)+a*(1-b))*q x^n by
      linear_combination b*q x^n*ea+a*q x^n*eb]
    have h : b*(1-a)+a*(1-b) ≤ (a+b)*q x := by
      rw [add_mul,add_comm (a*q x)]
      exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_left (s.bounds _ x hx).1 _) hb.le)
        (mul_le_mul_of_nonneg_left (sub_le_sub_left (s.bounds _ x hx).1 _) ha.le)
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_right h (pow_nonneg (qp hx) _)).trans_eq (mul_assoc _ _ _)
end
end Param
end PositiveFraction

set_option maxHeartbeats 3000000
namespace PositiveFraction.Param
open Filter Topology
noncomputable section
variable (s : Param)

def err (n : ℕ) (x : ℝ) :=
  x*(1+x)*deriv (s.R n) x - s.F x (s.R n x)

lemma err_bound (n : ℕ) (x : ℝ) (hx : 0 < x) :
    |s.err n x| ≤ s.R n x * ((s.A+s.E+n+1)*x*q x^n) := by
  induction n generalizing s with
  | zero =>
    simp only [err,R,F,deriv_const',Nat.cast_zero,add_zero,pow_zero,mul_one,one_pow,one_mul,mul_zero]
    rw [show (0:ℝ) - (s.A - (s.A-s.E+s.B*x) - (s.E+s.C*x)) = (s.B+s.C)*x by ring,
      abs_of_nonneg (mul_nonneg s.lo hx.le)]
    exact mul_le_mul_of_nonneg_right s.hi hx.le
  | succ n ih =>
    let u := s.shift.R n x
    let r := s.R (n+1) x
    have hu : 0 < u := s.shift.pos _ _ hx
    have hr : 0 < r := s.pos _ _ hx
    have hd := s.dp
    have e : r*(1+s.d*x*u) = 1 := by
      unfold r; rw [R]; exact inv_mul_cancel₀ (by change 1+s.d*x*u ≠ 0; positivity)
    obtain ⟨g,hg,dg⟩ := (good (s.shift.rep n)).differential
    have du := (dg x hx).differentiableAt.hasDerivAt
    have dr : HasDerivAt (s.R (n+1))
        (-(s.d*u + s.d*x*deriv (s.shift.R n) x)*r^2) x := by
      rw [R]
      convert! ((((hasDerivAt_id' x).const_mul s.d).mul du).const_add 1).inv
        (by change 1+s.d*x*u ≠ 0; positivity) using 1
      unfold r u
      rw [R]
      simp only [Pi.mul_apply,inv_pow,div_eq_mul_inv]
      ring
    have eq : s.err (n+1) x = -(s.d*x*r^2)*s.shift.err n x := by
      unfold err
      rw [dr.deriv]
      change x*(1+x)*(-(s.d*u+s.d*x*deriv (s.shift.R n) x)*r^2)-s.F x r =
        -(s.d*x*r^2)*(x*(1+x)*deriv (s.shift.R n) x-s.shift.F x u)
      simp only [F,shift]
      linear_combination
        (s.A*(1+r*(1+s.d*x*u))-(s.A-s.E+s.B*x)*r)*e - x*r^2*s.de
    rw [eq, abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ s.d*x*r^2)]
    apply le_trans (mul_le_mul_of_nonneg_left (ih s.shift) (by positivity))
    have a : s.shift.A+s.shift.E+n+1 = s.A+s.E+((n+1:ℕ):ℝ)+1 := by
      simp only [shift,Nat.cast_add,Nat.cast_one]; ring
    rw [a,pow_succ]
    let T := (s.A+s.E+((n+1:ℕ):ℝ)+1)*x*q x^n
    have pt : 0 ≤ T := by
      have := s.pa; have := s.pe; have := qp hx; unfold T; positivity
    have le : s.d*x*r^2*u ≤ r*q x := by
      have a : 1-r ≤ q x := sub_le_sub_left (s.bounds _ x hx).1 _
      apply le_trans _ (mul_le_mul_of_nonneg_left a hr.le)
      exact le_of_eq (by linear_combination r*e)
    convert! mul_le_mul_of_nonneg_right le pt using 1 <;>
      simp only [T,u,r] <;> ring

lemma close (n m : ℕ) (h : n ≤ m) (x : ℝ) (hx : 0 < x) :
    dist (s.R n x) (s.R m x) ≤ 2*q x^n := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Real.dist_eq, Nat.add_comm n l]
  exact (s.delta n l x hx).trans (mul_le_mul_of_nonneg_right
    (by linarith [(s.bounds n x hx).2,(s.bounds (l+n) x hx).2]) (pow_nonneg (qp hx) _))

lemma exists_limit :
    ∃ f : ℝ → ℝ, ∀ x : ℝ, 0 < x → Tendsto (fun n => s.R n x) atTop (𝓝 (f x)) := by
  have a (x : ℝ) : ∃ y : ℝ, 0 < x → Tendsto (fun n => s.R n x) atTop (𝓝 y) := by
    by_cases hx : 0 < x
    · have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (qp hx) (qu hx)).const_mul (2:ℝ)
      obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete
        (show CauchySeq (fun n => s.R n x) from cauchySeq_of_le_tendsto_0' _
          (fun n m h => s.close n m h x hx) (by simpa using t))
      exact ⟨y,fun _ => hy⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose f hf using a
  exact ⟨f,hf⟩
end
end PositiveFraction.Param

set_option maxHeartbeats 3000000
namespace PositiveFraction.Param
open Filter Topology
noncomputable section
variable (s : Param) (f : ℝ → ℝ)
variable (hf : ∀ x : ℝ, 0 < x → Tendsto (fun n => s.R n x) atTop (𝓝 (f x)))
include hf

lemma uniform : TendstoLocallyUniformlyOn s.R f atTop (Set.Ioi 0) := by
  apply isOpen_Ioi.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro x hx
  change 0 < x at hx
  have up : 0 < x+1 := by linarith
  have t : Tendsto (fun n : ℕ => 2*q (x+1)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (qp up) (qu up)).const_mul (2:ℝ)
  apply tendsto_uniformity_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (t.comp tendsto_fst)
  filter_upwards [tendsto_snd.eventually (Ioo_mem_nhds hx (show x < x+1 by linarith))] with z hz
  change dist (f z.2) (s.R z.1 z.2) ≤ 2*q (x+1)^z.1
  rw [dist_comm]
  apply le_of_tendsto (tendsto_const_nhds.dist (hf _ hz.1))
  filter_upwards [eventually_ge_atTop z.1] with m hm
  exact (s.close _ _ hm _ hz.1).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (qp hz.1) (qmono hz.1 hz.2.le) _) (by norm_num))

lemma continuous : ContinuousOn f (Set.Ioi 0) := by
  apply (s.uniform f hf).continuousOn
  refine Eventually.frequently (Eventually.of_forall fun n x hx => ?_)
  obtain ⟨_,_,d⟩ := (good (s.rep n)).differential
  exact (d x hx).continuousAt.continuousWithinAt

omit hf in
lemma err_zero (x : ℝ) (hx : 0 < x) :
    Tendsto (fun z : ℕ × ℝ => s.err z.1 z.2) (atTop ×ˢ 𝓝 x) (𝓝 0) := by
  have up : 0 < x+1 := by linarith
  let H := q (x+1)
  have t : Tendsto (fun n : ℕ => (s.A+s.E+n+1)*(x+1)*H^n) atTop (𝓝 0) := by
    have a := (tendsto_pow_atTop_nhds_zero_of_lt_one (qp up) (qu up)).const_mul (s.A+s.E+1)
    have b := tendsto_self_mul_const_pow_of_lt_one (qp up) (qu up)
    convert! (a.add b).mul_const (x+1) using 1
    · ext n; unfold H; ring
    · ring
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (t.comp tendsto_fst)
  filter_upwards [tendsto_snd.eventually (Ioo_mem_nhds hx (show x < x+1 by linarith))] with z hz
  have h := hz.1
  have hu := hz.2.le
  rw [Real.dist_eq,sub_zero]
  refine (s.err_bound z.1 z.2 h).trans ?_
  have ha := s.pa
  have he := s.pe
  have hq := qp h
  have hm := qmono h hu
  apply le_trans (mul_le_of_le_one_left (by positivity) (s.bounds z.1 z.2 h).2)
  change _ ≤ (s.A+s.E+z.1+1)*(x+1)*q (x+1)^z.1
  gcongr

lemma ode (x : ℝ) (hx : 0 < x) :
    HasDerivAt f (s.F x (f x)/(x*(1+x))) x := by
  let g := fun t => s.F t (f t)/(t*(1+t))
  have u := s.uniform f hf
  have v : TendstoLocallyUniformlyOn (fun n => deriv (s.R n)) g atTop (Set.Ioi 0) := by
    apply isOpen_Ioi.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
    intro y hy
    change 0 < y at hy
    let L := (atTop : Filter ℕ) ×ˢ 𝓝 y
    have ty : Tendsto (fun z : ℕ × ℝ => z.2) L (𝓝 y) := tendsto_snd
    have tf : Tendsto (fun z : ℕ × ℝ => f z.2) L (𝓝 (f y)) :=
      ((s.continuous f hf).continuousAt (isOpen_Ioi.mem_nhds hy)).tendsto.comp ty
    have tr : Tendsto (fun z : ℕ × ℝ => s.R z.1 z.2) L (𝓝 (f y)) :=
      tf.congr_uniformity (isOpen_Ioi.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp u y hy)
    have cont : Continuous (fun z : ℝ × ℝ => s.F z.1 z.2) := by unfold F; fun_prop
    have h := (cont.tendsto (y,f y))
    have c := h.comp (ty.prodMk_nhds tf)
    have r := h.comp (ty.prodMk_nhds tr)
    have den := ty.mul (ty.const_add 1)
    have ht : y*(1+y) ≠ 0 := by positivity
    have tg : Tendsto (fun z : ℕ × ℝ => deriv (s.R z.1) z.2) L (𝓝 (g y)) := by
      have b := ((s.err_zero y hy).add r).div den ht
      rw [zero_add] at b
      refine b.congr' ?_
      filter_upwards [ty.eventually (lt_mem_nhds hy)] with z hz
      change (s.err z.1 z.2 + s.F z.2 (s.R z.1 z.2))/(z.2*(1+z.2)) = _
      rw [err,sub_add_cancel,mul_div_cancel_left₀ _ (by positivity)]
    exact ((c.div den ht).prodMk_nhds tg).mono_right (nhds_le_uniformity _)
  refine hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_Ioi v
    (Eventually.of_forall fun n t ht => ?_) hf hx
  obtain ⟨_,_,d⟩ := (good (s.rep n)).differential
  exact (d t ht).differentiableAt.hasDerivAt
end
end PositiveFraction.Param

set_option maxHeartbeats 3200000
set_option maxRecDepth 4000
namespace PositiveFraction
open Filter Topology MidpointProduct MidpointMixture Real MeasureTheory Set
noncomputable section

def L (b : ℝ) (f : ℝ → ℝ) (x : ℝ) := b*(∫ t in (1:ℝ)..x, f t/t)

lemma derivL (b : ℝ) (f : ℝ → ℝ) (hc : ContinuousOn f (Ioi 0))
    (x : ℝ) (hx : 0 < x) : HasDerivAt (L b f) (b*(f x/x)) x := by
  have c : ContinuousOn (fun t => f t / t) (Ioi 0) :=
    hc.div continuousOn_id (fun t h => (show 0 < t from h).ne')
  have sub : uIcc 1 x ⊆ Ioi (0:ℝ) := fun _ h => (lt_min one_pos hx).trans_le h.1
  exact (intervalIntegral.integral_hasDerivAt_right ((c.mono sub).intervalIntegrable)
    (c.stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (c.continuousAt (isOpen_Ioi.mem_nhds hx))).const_mul b

lemma approximants (s : Param) (b : ℝ) (hb : 0 ≤ b)
    {p : ℕ} (h : ℝ → ℝ) (hh : ∀ x : ℝ, 0 < x → 0 < h x)
    (dh : ∀ x : ℝ, 0 < x → HasDerivAt h (speed p (h x)) x)
    (n : ℕ) : Class h (fun t => -2*L b (s.R n) (h t)) := by
  have g := good (s.rep n)
  have c : ContinuousOn (s.R n) (Ioi 0) := by
    obtain ⟨_,_,d⟩ := g.differential
    exact fun x hx => (d x hx).continuousAt.continuousWithinAt
  have gi : Good (fun t : ℝ => t⁻¹) := by simpa using Good.recip 0 1 le_rfl one_pos
  refine ⟨_,(((Good.const (2*b) (by positivity)).mul g).mul gi).mul (speed_good p),
    fun x hx => ?_⟩
  convert! ((derivL b _ c _ (hh x hx)).comp x (dh x hx)).const_mul (-2:ℝ) using 1
  ring

lemma limitL (s : Param) (f : ℝ → ℝ)
    (hf : ∀ x : ℝ, 0 < x → Tendsto (fun n => s.R n x) atTop (𝓝 (f x)))
    (b x : ℝ) (hx : 0 < x) :
    Tendsto (fun n => L b (s.R n) x) atTop (𝓝 (L b f x)) := by
  have sub : uIoc 1 x ⊆ Ioi (0:ℝ) := fun _ h => (lt_min one_pos hx).trans h.1
  apply Tendsto.const_mul
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun y : ℝ => 1/y)
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n =>
      Eventually.of_forall fun y hy => ?_) ?_ (Eventually.of_forall fun y hy => ?_)
  · obtain ⟨_,_,d⟩ := (good (s.rep n)).differential
    have c : ContinuousOn (s.R n) (uIoc 1 x) :=
      fun y hy => (d y (sub hy)).continuousAt.continuousWithinAt
    exact (c.div continuousOn_id fun t h => (show 0 < t from sub h).ne').aestronglyMeasurable
      measurableSet_uIoc
  · have h : 0 < y := sub hy
    rw [Real.norm_eq_abs,abs_of_pos (div_pos (s.pos n y h) h)]
    exact div_le_div_of_nonneg_right (s.bounds _ y h).2 h.le
  · exact ContinuousOn.intervalIntegrable (continuousOn_const.div continuousOn_id
      fun y hy => ((lt_min one_pos hx).trans_le hy.1).ne')
  · exact (hf y (sub hy)).div_const _

end
end PositiveFraction

open PositiveFraction Filter Topology in
theorem op4040_high_profile (P b : ℝ) (hp : 0 < P) (hb : 0 < b) :
    ∃ R L : ℝ → ℝ, (∀ x : ℝ, 0 < x →
      0 ≤ R x ∧ R x ≤ 1 ∧
      HasDerivAt R ((P+b-(P+(P+1/2)*x)*R x-b*(1+x)*(R x)^2)/(x*(1+x))) x ∧
      HasDerivAt L (b*(R x/x)) x) ∧
    ∀ {p N : ℕ} (a u : Fin N → ℝ), (∀ i, 0 < a i) →
      ∀ h : ℝ → ℝ, (∀ x : ℝ, 0 < x → 0 < h x) →
      (∀ x : ℝ, 0 < x → HasDerivAt h (((1+h x)/h x)^p * h x / (h x+p)) x) →
      0 ≤ ∑ i, ∑ j, u i*u j * Real.exp (-2*L (h ((a i+a j)/2))) := by
  let s : Param := ⟨P+b,P+1/2,b,b,by linarith,hb.le,le_rfl,by linarith,by linarith,by linarith⟩
  obtain ⟨f,hf⟩ := s.exists_limit
  refine ⟨f,L b f,fun x hx => ⟨ge_of_tendsto' (hf x hx) (fun n => (s.pos n x hx).le),
    le_of_tendsto' (hf x hx) (fun n => (s.bounds n x hx).2), ?_,
    derivL b _ (s.continuous f hf) x hx⟩,?_⟩
  · convert! s.ode f hf x hx using 1
    simp only [s,Param.F]
    ring
  intro p N a u ha h hh dh
  have cv (i j : Fin N) := limitL s f hf b _ (hh _ (half_pos (add_pos (ha i) (ha j))))
  refine ge_of_tendsto' (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (((cv i j).const_mul (-2:ℝ)).rexp).const_mul (u i*u j)) ?_
  intro n
  exact MidpointMixture.exp_form h hh dh a u ha _ (approximants s b hb.le h hh dh n)
