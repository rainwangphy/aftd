import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableTwoCodes
import AFTD.Kb.Tcs.FlatObservableScalarCompressionBound
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.FlatObservableUnitarySymmetryTrace
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization

/-!
# flat_observable_kernel_trace_gap

Topic: quantum   Node: 6ebe49c02fb9

Provenance: helper lemma. OP-4066. A necessary test for failure of the proposed single-code rigidity step. Combines the scalar compression residual inequality with a projection onto the one-sided kernel. Experiment 80801.

Let k be an integer at least five, r=k², and m and n nonnegative integers with m=k(r−k)+1+n and m+r+1<k(r+1). Let A be m traceless Hermitian complex r by r matrices with trace(A i times A j) equal to the Kronecker delta. Suppose that for some positive real c, for every complex column x of length r the sum over i of (xᴴ A i x)² equals c times (xᴴ x)². Let P be a Hermitian projection of trace k such that P A i P is always a scalar multiple of P. Suppose Y j form any family of n complex matrices in the complex span of the A i, so Y j equals the sum of trace(A i Y j) times A i over i. Assume trace((Y i)ᴴ Y j) is the Kronecker delta and P Y j = 0 for every j. Define B as k times the sum of trace(A i P) times A i over i. Then (k(k−5)(k−1)+7)(k−1−cr) is strictly less than 2k times the sum of n and the sum over j of the real parts of trace((Y j)ᴴ B Y j).
-/

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatGap
noncomputable section
open QUniform FlatCode FlatAction
set_option maxHeartbeats 2200000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
variable {r m n k : ℕ} {A : Fam r m} {Y : Fam r n} {c t : ℝ} {B P : Mat r}

def aux (A : Fam r m) (Y : Fam r n) (i : Fin m) : Mat r :=
  ∑ j, (A i * (Y j)ᴴ).trace • Y j

lemma dot (ha : ∀ i, (A i).IsHermitian)
    (yp : ∀ j, part A (Y j) = Y j)
    (Z : Mat r →ₗ[ℂ] Mat r) :
    ∑ i, ((aux A Y i)ᴴ * Z (A i)).trace =
      ∑ j, ((Y j)ᴴ * Z (Y j)).trace := by
  have e (j : Fin n) (i : Fin m) : star (A i * (Y j)ᴴ).trace = (A i * Y j).trace := by
    rw [← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,(ha i).eq,
      trace_mul_comm]
  simp only [aux,conjTranspose_sum,conjTranspose_smul,Matrix.sum_mul,Matrix.smul_mul,
    trace_sum,e,trace_smul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have h := congrArg (fun X => ((Y j)ᴴ * Z X).trace) (yp j)
  simpa only [part,map_sum,map_smul,Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul] using h

lemma dot_norm (ha : ∀ i, (A i).IsHermitian)
    (yp : ∀ j, part A (Y j) = Y j)
    (yg : ∀ i j, ((Y i)ᴴ * Y j).trace = if i=j then 1 else 0) :
    ∑ i, energy (aux A Y i) = n := by
  let Z : Mat r →ₗ[ℂ] Mat r := {
    toFun := fun X => ∑ j, (X * (Y j)ᴴ).trace • Y j
    map_add' := by intros; simp [Matrix.add_mul,trace_add,add_smul,sum_add_distrib]
    map_smul' := by intros; simp [trace_smul,smul_sum,smul_smul] }
  have zy (i : Fin n) : Z (Y i) = Y i := by
    have he (j : Fin n) : (Y i * (Y j)ᴴ).trace = if j=i then 1 else 0 := by
      rw [trace_mul_comm,yg]
    simp [Z,he]
  have v := dot ha yp Z
  simp only [zy,yg,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at v
  change ∑ i, ((aux A Y i)ᴴ * Z (A i)).trace.re = n
  rw [← Complex.re_sum,v,Complex.natCast_re]

lemma cross (ha : ∀ i, (A i).IsHermitian) (yp : ∀ j, part A (Y j) = Y j) (B : Mat r) :
    ∑ i, ((aux A Y i)ᴴ * part A (B*A i)).trace.re =
      ∑ j, ((Y j)ᴴ * (B*Y j)).trace.re := by
  let Z : Mat r →ₗ[ℂ] Mat r := {
    toFun := fun X => part A (B * X)
    map_add' := by intros; simp [Matrix.mul_add,part_add]
    map_smul' := by intros; simp [Matrix.mul_smul,part_scale] }
  have v := dot ha yp Z
  change ∑ i, ((aux A Y i)ᴴ * part A (B*A i)).trace =
    ∑ j, ((Y j)ᴴ * part A (B*Y j)).trace at v
  rw [← Complex.re_sum,← Complex.re_sum,v]
  congr 1
  exact sum_congr rfl fun j _ => by rw [← self,← part_star ha,yp]

lemma add_energy (X Y : Mat r) : energy (X+Y) = energy X + energy Y + 2*(Xᴴ*Y).trace.re := by
  simpa [sub_eq_add_neg] using cs0 X Y 1 (-1)

lemma adjusted (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (et : t=c*r) (tp : 0 < t) (rp : 0 < (r:ℝ)) {B : Mat r} (bh : B.IsHermitian)
    (bp : part A B=B) (bn : energy B=r*t) (bt : B.trace=0)
    (yp : ∀ j, part A (Y j) = Y j)
    (yg : ∀ i j, ((Y i)ᴴ * Y j).trace = if i=j then 1 else 0)
    (yb : ∀ i, (B * Y i).trace = 0) :
    2*(t-1)*(B*B*B).trace.re ≤ r*t*((t-1)^2+
      (n+t*(t*(t+3)-r)+2*∑ j, ((Y j)ᴴ * (B*Y j)).trace.re)) := by
  let b := fun i => (A i * B).trace.re
  obtain ⟨cb,sb⟩ := coord ha bh bp bn
  change ∑ j, (b j:ℂ) • A j = B at cb
  have e : ∑ i, energy (part A (B * A i)) = t*(t*(t+3)-r) := by
    rw [genR h ha ht hg,bp,bn,bt,map_zero,et]
    ring
  have s : ∑ i, energy ((b i:ℂ) • B) = (r*t)^2 := by
    simp_rw [esc,Complex.normSq_ofReal,← sq,← sum_mul]
    change (∑ i, b i^2) * energy B = _
    rw [show ∑ i, b i^2 = (r:ℝ)*t from sb,bn,sq]
  have eq : ∑ i, (((b i:ℂ) • B)ᴴ * part A (B*A i)).trace = (B*B*B).trace := by
    have e1 (i : Fin m) : (((b i:ℂ) • B)ᴴ * part A (B*A i)).trace =
        (B*B*((b i:ℂ) • A i)).trace := by
      rw [conjTranspose_smul,bh.eq,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,
        trace_smul,← self (A:=A),bp,Matrix.mul_smul,trace_smul,Matrix.mul_assoc]
    simp_rw [e1]
    rw [← trace_sum,← Matrix.mul_sum,cb]
  let W := fun i => aux A Y i + part A (B*A i)
  have zw (i : Fin m) : (B*aux A Y i).trace = 0 := by
    simp [aux,Matrix.mul_sum,trace_sum,trace_smul,yb]
  have fw (i : Fin m) : (((b i:ℂ) • B)ᴴ * W i).trace =
      (((b i:ℂ) • B)ᴴ * part A (B*A i)).trace := by
    simp only [W,Matrix.mul_add,trace_add]
    rw [conjTranspose_smul,bh.eq,Matrix.smul_mul,trace_smul,zw,smul_zero,zero_add]
  have ew : ∑ i, energy (W i) = n+t*(t*(t+3)-r)+2*∑ j, ((Y j)ᴴ * (B*Y j)).trace.re := by
    simp only [W,add_energy,sum_add_distrib,← mul_sum,dot_norm ha yp yg,cross ha yp B,e]
  have he := FlatAction.cs (fun i => (b i:ℂ) • B) W
  simp_rw [fw] at he
  rw [eq,s,ew] at he
  have hi : (B*B*B).trace.re^2 ≤ ((r:ℝ)*t)^2*(n+t*(t*(t+3)-r)+2*∑ j, ((Y j)ᴴ * (B*Y j)).trace.re) := by
    refine le_trans ?_ he
    rw [Complex.normSq_apply,sq]
    nlinarith [sq_nonneg (B*B*B).trace.im]
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)*t by positivity)
  nlinarith only [hi,sq_nonneg ((B*B*B).trace.re-(r:ℝ)*t*(t-1))]

lemma numbers {j t u v : ℝ} (hj : 5 ≤ j) (hu : 0 ≤ u)
    (hn : t*(j^2+1)=j*(j^2-j)+1+u) (hs : t+1<j)
    (hw : 2*(t-1)*(2*j*(t+1)^2-j^2*(t+3)) ≤
      j^2*((t-1)^2+(u+t*(t*(t+3)-j^2)+2*v))) :
    (j*(j-5)*(j-1)+7)*(j-1-t) < 2*j*(u+v) := by
  let d := j-1-t
  have dp : 0 < d := by unfold d; linarith
  have eq : (j^2+1)*d = j-2-u := by unfold d; linarith only [hn]
  have jp : 0 < j := by linarith
  have jd : j*d ≤ 1 := by
    apply le_of_mul_le_mul_left _ jp
    nlinarith only [eq,hu,dp]
  have sm : 5*d ≤ 1 := by nlinarith only [jd,mul_le_mul_of_nonneg_right hj dp.le]
  have pos : 0 < (j-4)*d^2+(3*j-9)*(1-j*d)+(2-8*d) := by
    have a := mul_nonneg (show 0 ≤ j-4 by linarith) (sq_nonneg d)
    have b := mul_nonneg (show 0 ≤ 3*j-9 by linarith) (sub_nonneg.mpr jd)
    linarith
  have f := mul_pos dp pos
  have hx : 2*(t-1)*(2*(t+1)^2-j*(t+3)) ≤
      j*((t-1)^2+(u+t*(t*(t+3)-j^2)+2*v)) := by
    apply le_of_mul_le_mul_left _ jp
    linarith only [hw]
  have e := congrArg (fun x : ℝ => j*x) hn
  unfold d at f
  linarith only [f,hx,e]
end
end FlatGap

theorem flat_observable_kernel_trace_gap {r m k n : ℕ} (hr : r=k^2) (hk : 5 ≤ k)
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (hc : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (P : Matrix (Fin r) (Fin r) ℂ) (ph : P.IsHermitian) (pp : P * P = P) (pk : P.trace = k)
    (hp : ∀ i, ∃ a : ℂ, P * A i * P = a • P)
    (hn : m+k*k=k*r+1+n) (hm : m+r+1<k*(r+1))
    (Y : Fin n → Matrix (Fin r) (Fin r) ℂ)
    (yp : ∀ j, (∑ i, (A i * Y j).trace • A i) = Y j)
    (yg : ∀ i j, ((Y i).conjTranspose * Y j).trace = if i=j then 1 else 0)
    (yd : ∀ j, P * Y j = 0) :
    let B := (k:ℂ) • (∑ i, (A i * P).trace • A i)
    ((k:ℝ)*(k-5)*(k-1)+7)*(k-1-c*r) <
      2*(k:ℝ)*(n+∑ j, ((Y j).conjTranspose * (B * Y j)).trace.re) := by
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using hf x
  let t := c*(r:ℝ)
  have kp : 0 < k := by omega
  have rp : 0 < (r:ℝ) := by rw [hr]; positivity
  have tp : 0 < t := by unfold t; positivity
  have jk : 5 ≤ (k:ℝ) := by exact_mod_cast hk
  have er : (r:ℝ)=(k:ℝ)^2 := by exact_mod_cast hr
  have st : (m:ℝ) = t*(r+1) := by rw [QUniform.scale h ht hg]; unfold t; ring
  have hn' : t*((k:ℝ)^2+1)=k*((k:ℝ)^2-k)+1+n := by
    have eq : (m:ℝ)+k*k=k*(r:ℝ)+1+n := by exact_mod_cast hn
    rw [← er,← st]
    linarith only [eq]
  have lt : t+1 < (k:ℝ) := by
    have a : (m:ℝ)+r+1<k*((r:ℝ)+1) := by exact_mod_cast hm
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (r:ℝ)+1 by positivity)
    linarith only [a,st]
  have one : 1 < t := by
    by_contra! low
    have e := mul_le_mul_of_nonneg_right low (show 0 ≤ (k:ℝ)^2+1 by positivity)
    have e' := mul_le_mul_of_nonneg_right jk (show 0 ≤ (k:ℝ)^2-k by nlinarith)
    nlinarith [show 0 ≤ (n:ℝ) by positivity]
  obtain ⟨B,z⟩ := FlatPair.build hr (by omega) hc h ha ht hg (t:=t) rfl ph pp pk hp
  have yp' : ∀ j, QUniform.part A (Y j)=Y j := yp
  have yb (j : Fin n) : (B*Y j).trace=0 := by
    rw [z.link,Matrix.smul_mul,trace_smul,FlatAction.self,yp',yd,trace_zero,smul_zero]
  have up := FlatGap.adjusted h ha ht hg (t:=t) rfl tp rp z.bh z.bp z.bn z.bt yp' yg yb
  have low := (FlatCode.residual z.bh z.bn z.bt z.ph z.pp z.pk z.be tp z.pos).2
  rw [er] at up low
  change _ < 2*(k:ℝ)*(n+∑ j, ((Y j)ᴴ * (((k:ℂ) • QUniform.part A P) * Y j)).trace.re)
  rw [← z.link]
  refine FlatGap.numbers jk (by positivity) hn' lt ?_
  apply le_of_mul_le_mul_left _ tp
  linarith only [up,mul_le_mul_of_nonneg_left low (show 0 ≤ 2*(t-1) by linarith)]
