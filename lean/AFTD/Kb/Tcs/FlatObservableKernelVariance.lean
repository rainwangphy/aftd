import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableSingleCodeSquareRootGap
import AFTD.Kb.Tcs.FlatObservableTwoCodes
import AFTD.Kb.Tcs.FlatObservableKernelTraceGap
import AFTD.Kb.Tcs.FlatObservableFamilyCovariance
import AFTD.Kb.Tcs.FlatObservableScalarCompressionBound
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.FlatObservableUnitarySymmetryTrace
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.FlatObservableMinimalColoring

/-!
# flat_observable_kernel_variance

Topic: quantum   Node: bc96c2d4fc87

Provenance: helper lemma. OP-4066. A quantitative necessary condition for a gap, obtained by shifting the multiplication argument of flat_observable_kernel_trace_gap toward the code projection. Experiments 83102, 83125, 83127.

Let k,r,m be nonnegative integers with k ≥ 10 and r = k². Let A be m traceless Hermitian complex r by r matrices with trace(A i A j) equal to the Kronecker delta. Suppose c is positive and the sum over i of (xᴴ A i x)² equals c times (xᴴ x)² for every complex column x of length r. Let P be a Hermitian idempotent matrix of trace k such that each P A i P is a complex scalar multiple of P. Write W for the complex span of the A i. Let n be a nonnegative integer satisfying m+k²=kr+1+n. Assume g=k(r+1)−(m+r+1)>0. For any n matrices Y j in W with P Y j=0 and trace((Y i)ᴴ Y j) equal to the Kronecker delta, set E equal to the sum of Y i times (Y i)ᴴ. Then r Re trace(E E)−n² is strictly greater than (k−√k−3)² g, and Re trace(E E) is strictly greater than n c.
-/

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatTilt
noncomputable section
open QUniform FlatCode FlatAction FlatPair FlatGap FlatCov FlatColor
set_option maxHeartbeats 2600000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
variable {r m k n : ℕ} {A : Fam r m} {Y : Fam r n} {c t : ℝ} {B P : Mat r}

lemma estimate (ha : ∀ i, (A i).IsHermitian)
    (tp : 0 < t) (rp : 0 < (r:ℝ)) (bh : B.IsHermitian)
    (bp : part A B=B) (bn : energy B=r*t)
    (yp : ∀ j, part A (Y j) = Y j)
    (yg : ∀ i j, ((Y i)ᴴ * Y j).trace = if i=j then 1 else 0)
    (yb : ∀ i, (B * Y i).trace = 0) (V : Mat r) (u x : ℝ) :
    2*x*(B*B*V).trace.re ≤ r*t*(x^2+(u^2*n+
      (∑ i, energy (part A (V*A i)))+2*u*∑ j, ((Y j)ᴴ*(V*Y j)).trace.re)) := by
  let W := fun i => (u:ℂ) • aux A Y i + part A (V*A i)
  have zw (i : Fin m) : (B*aux A Y i).trace = 0 := by
    simp [aux,Matrix.mul_sum,trace_sum,trace_smul,yb]
  have ew : ∑ i, energy (W i) = u^2*n+
      (∑ i, energy (part A (V*A i)))+2*u*∑ j, ((Y j)ᴴ*(V*Y j)).trace.re := by
    simp only [W,add_energy,esc,Complex.normSq_ofReal,conjTranspose_smul,
      Matrix.smul_mul,trace_smul,Complex.star_def,Complex.conj_ofReal,smul_eq_mul,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      sum_add_distrib,← mul_sum,dot_norm ha yp yg,cross ha yp V, sq,mul_assoc]
  have fw (i : Fin m) : ((atom A B i)ᴴ * W i).trace =
      ((atom A B i)ᴴ * part A (V*A i)).trace := by
    simp only [atom,W,conjTranspose_smul,bh.eq,Matrix.smul_mul,Matrix.mul_add,
      Matrix.mul_smul,trace_smul,trace_add,zw,smul_zero,zero_add]
  have yy : (B*B).trace.re=r*t := by simpa only [energy,bh.eq] using bn
  have e : ∑ i, energy (atom A B i) = ((r:ℝ)*t)^2 := by
    rw [← yy,← atom_inner ha bh bp bh]
    rfl
  have h := FlatAction.cs (atom A B) W
  simp_rw [fw] at h
  rw [e,ew] at h
  have a := (Complex.re_sq_le_normSq (∑ i, ((atom A B i)ᴴ * part A (V*A i)).trace)).trans h
  rw [Complex.re_sum,FlatPair.eval ha bh bp V] at a
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)*t by positivity)
  nlinarith only [a,sq_nonneg ((B*B*V).trace.re - (r:ℝ)*t*x)]

lemma tilt (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (et : t=c*r) (tp : 0 < t) (rp : 0 < (r:ℝ))
    (z : Mark A k t P B) (er : (r:ℝ)=(k:ℝ)^2)
    (yp : ∀ j, part A (Y j) = Y j)
    (yg : ∀ i j, ((Y i)ᴴ * Y j).trace = if i=j then 1 else 0)
    (yd : ∀ j, P*Y j=0) (u : ℝ) :
    2*(u*(t-1))*((B*B*B).trace.re+(u-1)*(r*t*(t-1))) ≤
    r*t*((u*(t-1))^2+(u^2*n+(u^2*t*(t*(t+3)-r)+(u-1)^2*t*(t+1)*(k-1-t))+
      2*u*((∑ j, ((Y j)ᴴ*(B*Y j)).trace.re) - (u-1)*n))) := by
  let M : Mat r := 1+B-(k:ℂ) • P
  let V : Mat r := (u:ℂ) • B - ((u-1:ℝ):ℂ) • M
  have yb (j : Fin n) : (B*Y j).trace=0 := by
    rw [z.link,Matrix.smul_mul,trace_smul,FlatAction.self,yp,yd,trace_zero,smul_zero]
  have mt : M.trace=0 := by
    have e : (r:ℂ)=(k:ℂ)^2 := by exact_mod_cast er
    simp [M,trace_add,trace_sub,z.bt,trace_smul,z.pk,e,sq]
  have mp : part A M=0 := by
    have p : part A 1 = 0 := by simp [part,ht]
    rw [show M=1+B-(k:ℂ) • P from rfl,part_sub,part_add,p,z.bp,part_scale,← z.link,
      zero_add,sub_self]
  have bm : (Bᴴ*M).trace=0 := by
    rw [z.bh.eq,← z.bp,FlatAction.self,mp,Matrix.mul_zero,trace_zero]
  have ev : energy V = u^2*(r*t)+(u-1)^2*(r*(k-1-t)) := by
    have em : energy M = (r:ℝ)*(k-1-t) := FlatDeficit.residual_energy z er
    rw [show V=(u:ℂ) • B - ((u-1:ℝ):ℂ) • M from rfl,cs0,z.bn,em,bm,mul_zero,
      Complex.zero_re,Complex.normSq_ofReal,Complex.normSq_ofReal]
    ring
  have pv : part A V = (u:ℂ) • B := by
    simp only [V,part_sub,part_scale,mp,z.bp,smul_zero,sub_zero]
  have vt : V.trace=0 := by simp [V,trace_sub,trace_smul,z.bt,mt]
  have e : ∑ i, energy (part A (V*A i)) =
      u^2*t*(t*(t+3)-r)+(u-1)^2*t*(t+1)*(k-1-t) := by
    rw [genR h ha ht hg,ev,pv,esc,z.bn,vt,map_zero,Complex.normSq_ofReal,et]
    ring
  have form : V=B+((u-1:ℝ):ℂ) • ((k:ℂ) • P - 1) := by
    unfold V M
    push_cast
    module
  have v (j : Fin n) : ((Y j)ᴴ*(V*Y j)).trace.re =
      ((Y j)ᴴ*(B*Y j)).trace.re - (u-1) := by
    rw [form,Matrix.add_mul,Matrix.smul_mul,Matrix.sub_mul,Matrix.smul_mul,yd,
      smul_zero,Matrix.one_mul,zero_sub,smul_neg,← sub_eq_add_neg,Matrix.mul_sub,
      Matrix.mul_smul,trace_sub,trace_smul,yg,if_pos rfl,smul_eq_mul,mul_one,
      Complex.sub_re,Complex.ofReal_re]
  have f : ∑ j, ((Y j)ᴴ*(V*Y j)).trace.re =
      (∑ j, ((Y j)ᴴ*(B*Y j)).trace.re) - (u-1)*n := by
    simp_rw [v,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have b : (B*B).trace = ((r:ℝ)*t:ℝ) := by
    simpa only [z.bh.eq,z.bn] using (ec B).symm
  have q : (B*B*V).trace.re=(B*B*B).trace.re+(u-1)*(r*t*(t-1)) := by
    rw [form,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_smul,
      Matrix.mul_one,Matrix.mul_assoc B B P,z.be,Matrix.mul_smul,z.be,
      trace_add,trace_smul,trace_sub,trace_smul,trace_smul,trace_smul,z.pk,b]
    simp only [smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im,Complex.sub_re,er]
    ring
  have a := estimate ha tp rp z.bh z.bp z.bn yp yg yb V u (u*(t-1))
  rwa [e,f,q] at a

lemma number {k t d u n v y : ℝ}
    (hk : 10 ≤ k) (hn : 0 ≤ n) (hd : 0 < d) (et : d=k-1-t)
    (en : n+(k^2+1)*d+2=k) (hu : 0 < u) (eu : u^2=k)
    (lo : t*(2*k*(t+1)^2-k^2*(t+3)) ≤ y)
    (up : 2*(u*(t-1))*(y+(u-1)*(k^2*t*(t-1))) ≤
      k^2*t*((u*(t-1))^2+(u^2*n+(u^2*t*(t*(t+3)-k^2)+(u-1)^2*t*(t+1)*(k-1-t))+
        2*u*(v - (u-1)*n)))) :
    (k-u-3)*((k^2+1)*d) < k*(n+v) := by
  have kp : 0 < k := by linarith
  have kd : k*d ≤ 1 := by
    apply le_of_mul_le_mul_left _ kp
    linarith only [en,hn,hd]
  have ds : d ≤ 1 := by nlinarith
  have tp : 1 < t := by linarith
  have low := mul_le_mul_of_nonneg_left lo
    (show 0 ≤ 2*(u*(t-1)) from by have p : 0 < t-1 := sub_pos.mpr tp; positivity)
  have step : d*(k*(2*u-1)*t*(t+1)-k^2*u^2*(1+d)-4*u*(t^2-1)) ≤
      2*k*u*(n+v) := by
    apply le_of_mul_le_mul_left _ (show 0 < k*t by exact mul_pos kp (by linarith))
    rw [mul_add (2*(u*(t-1)))] at up
    rw [et] at en ⊢
    have e := congrArg (fun b : ℝ => k^2*t*u^2*b) en
    linarith only [low,up,e]
  rw [eu] at step
  have a : k^2-k-2 ≤ t*(t+1) := by
    rw [et] at kd
    nlinarith only [kd,hd,et,sq_nonneg (k-1-t)]
  have b : t*(t+1)+k^2*(1+d) ≤ 2*k^2 := by
    have x : t*(t+1) ≤ (k-1)*k := by nlinarith
    linarith only [x,mul_le_mul_of_nonneg_left kd kp.le]
  have c : t^2-1 ≤ k^2-2*k := by nlinarith
  have f : 2*u*(k-u-3)*(k^2+1) <
      k*(2*u-1)*t*(t+1)-k^2*k*(1+d)-4*u*(t^2-1) := by
    have e : u^2*(k^2+1)=k*(k^2+1) := by rw [eu]
    linarith only [e,mul_le_mul_of_nonneg_left a (show 0 ≤ 2*k*u by positivity),
      mul_le_mul_of_nonneg_left b kp.le,mul_le_mul_of_nonneg_left c
        (show 0 ≤ 4*u by positivity),mul_pos kp hu,hu,kp]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*u by positivity)
  linarith only [step,mul_lt_mul_of_pos_left f hd]

lemma centered (z : Mark A k t P B) (er : (r:ℝ)=(k:ℝ)^2)
    (rp : 0 < (r:ℝ)) (yg : ∀ i j, ((Y i)ᴴ * Y j).trace = if i=j then 1 else 0)
    (yd : ∀ j, P*Y j=0) :
    ((n:ℝ)+∑ j, ((Y j)ᴴ*(B*Y j)).trace.re)^2 ≤
      (k-1-t)*((r:ℝ)*energy (∑ j, Y j * (Y j)ᴴ) - n^2) := by
  let M : Mat r := 1+B-(k:ℂ) • P
  let E : Mat r := ∑ j, Y j * (Y j)ᴴ
  let C : Mat r := (r:ℂ) • E - (n:ℂ) • (1 : Mat r)
  have mh : Mᴴ=M := by simp [M,z.bh.eq,z.ph.eq]
  have mt : M.trace=0 := by
    have e : (r:ℂ)=(k:ℂ)^2 := by exact_mod_cast er
    simp [M,trace_add,trace_sub,z.bt,trace_smul,z.pk,e,sq]
  have tr (i : Fin n) : (M*(Y i*(Y i)ᴴ)).trace =
      1 + ((Y i)ᴴ*(B*Y i)).trace := by
    rw [← Matrix.mul_assoc,trace_mul_comm]
    simp only [M,Matrix.sub_mul,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,yd,
      smul_zero,sub_zero,Matrix.mul_add,trace_add,yg,if_true]
  have ee : (M*E).trace.re = (n:ℝ)+∑ j, ((Y j)ᴴ*(B*Y j)).trace.re := by
    simp [E,Matrix.mul_sum,trace_sum,tr,Complex.re_sum,sum_add_distrib]
  have te : E.trace=(n:ℂ) := by
    have e (i : Fin n) : (Y i*(Y i)ᴴ).trace=1 := by rw [trace_mul_comm,yg,if_pos rfl]
    simp [E,trace_sum,e]
  have eq : energy C = r*((r:ℝ)*energy E-n^2) := by
    have ei : energy (1 : Mat r)=r := by simp [energy]
    unfold C
    rw [cs0,Matrix.mul_one,trace_conjTranspose,te,ei]
    norm_num [Complex.normSq_apply]
    ring
  have p : (Mᴴ*C).trace.re = r*(n+∑ j, ((Y j)ᴴ*(B*Y j)).trace.re) := by
    unfold C
    rw [mh,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,
      trace_sub,trace_smul,trace_smul,mt,smul_zero,sub_zero,smul_eq_mul,Complex.mul_re,
      Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,ee]
  have q : Complex.normSq (Mᴴ*C).trace ≤ energy M * energy C := by
    simpa using FlatAction.cs (fun _ : Fin 1 => M) (fun _ : Fin 1 => C)
  have v := (Complex.re_sq_le_normSq _).trans q
  have em : energy M = (r:ℝ)*(k-1-t) := FlatDeficit.residual_energy z er
  rw [p,eq,em] at v
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)^2 by positivity)
  change _ ≤ (r:ℝ)^2*((k-1-t)*((r:ℝ)*energy E-n^2))
  linarith only [v]

lemma variance {k u g d n t w v : ℝ} (hk : 10 ≤ k) (eu : u^2=k)
    (hg : 1 ≤ g) (eg : g=(k^2+1)*d) (et : d=k-1-t)
    (hn : n+g+2=k) (np : 0 ≤ n)
    (hw : (k-u-3)*g < k*w) (hc : w^2 ≤ d*(k^2*v-n^2)) :
    (k-u-3)^2*g < k^2*v-n^2 ∧ n*t < k^2*v := by
  have gp : 0 < g := by linarith
  have dp : 0 < d := pos_of_mul_pos_right (eg ▸ gp : 0 < (k^2+1)*d) (by positivity)
  have uq : (5*k-27) ≤ 6*(k-u-3) := by nlinarith [sq_nonneg (u-3)]
  have kp : 0 < k-u-3 := by linarith
  have big : 2*(k-3) < (k-u-3)^2 := by
    nlinarith only [sq_nonneg (k-10),hk,
      pow_le_pow_left₀ (by linarith : 0 ≤ 5*k-27) uq 2]
  have vv : 0 ≤ k^2*v-n^2 := by
    apply nonneg_of_mul_nonneg_right (le_trans (sq_nonneg w) hc) dp
  have val : (k-u-3)^2*g < k^2*v-n^2 := by
    apply lt_of_mul_lt_mul_left _ gp.le
    have ub : k^2*d ≤ g := by linarith
    linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg k),
      mul_le_mul_of_nonneg_right ub vv,
      pow_lt_pow_left₀ hw (mul_pos kp gp).le (by decide : 2 ≠ (0:ℕ))]
  have f : n*(t-n) ≤ 2*(k-3)*g := by
    have b : t-n ≤ 2*g := by linarith
    linarith only [mul_le_mul_of_nonneg_left b np,
      mul_le_mul_of_nonneg_right (by linarith : n ≤ k-3) gp.le]
  exact ⟨val,by linarith only [val,mul_lt_mul_of_pos_right big gp,f]⟩
end
end FlatTilt

theorem flat_observable_kernel_variance {r m k n : ℕ} (hr : r=k^2) (hk : 10 ≤ k)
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
    let E := ∑ i, Y i * (Y i).conjTranspose
    let g := (k:ℝ)*(r+1)-(m+r+1)
    ((k:ℝ)-Real.sqrt k-3)^2*g < r*(E*E).trace.re - (n:ℝ)^2 ∧
    (n:ℝ)*c < (E*E).trace.re := by
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using hf x
  let t := c*(r:ℝ)
  have kp : 0 < k := by omega
  have rp : 0 < (r:ℝ) := by rw [hr]; positivity
  have tp : 0 < t := by unfold t; positivity
  have jk : 10 ≤ (k:ℝ) := by exact_mod_cast hk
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

  obtain ⟨B,z⟩ := FlatPair.build hr (by omega) hc h ha ht hg (t:=t) rfl ph pp pk hp
  have yp' : ∀ j, QUniform.part A (Y j)=Y j := yp
  have u := FlatTilt.tilt h ha ht hg (t:=t) rfl tp rp z er yp' yg yd (Real.sqrt k)
  have l := (FlatCode.residual z.bh z.bn z.bt z.ph z.pp z.pk z.be tp z.pos).2
  have a := FlatTilt.centered z er rp yg yd
  rw [er] at l u a
  let d := (k:ℝ)-1-t
  have dp : 0 < d := by unfold d; linarith
  have en : (n:ℝ)+((k:ℝ)^2+1)*d+2=k := by unfold d; linarith only [hn']
  have ks : 0 < Real.sqrt (k:ℝ) := by positivity
  have es := Real.sq_sqrt (show 0 ≤ (k:ℝ) by positivity)
  have np : 0 ≤ (n:ℝ) := by positivity
  have low := FlatTilt.number jk np dp rfl en ks es l u
  let g := (k:ℝ)*(r+1)-(m+r+1)
  have eg : g=((k:ℝ)^2+1)*d := by unfold g d; rw [st,er]; ring
  have gp : 1 ≤ g := by
    have gi : m+r+1+1 ≤ k*(r+1) := hm
    have ge : (m:ℝ)+r+1+1 ≤ k*((r:ℝ)+1) := by exact_mod_cast gi
    unfold g
    linarith
  rw [← eg] at en low
  have v := FlatTilt.variance jk es gp eg rfl en np low a
  let E := ∑ i, Y i * (Y i)ᴴ
  have eh : Eᴴ=E := by simp [E,Matrix.conjTranspose_sum]
  have ve : FlatAction.energy (∑ i, Y i * (Y i)ᴴ) = (E*E).trace.re := by
    change FlatAction.energy E = _
    rw [FlatAction.energy,eh]
  rw [ve,← er] at v
  refine ⟨v.1,?_⟩
  apply lt_of_mul_lt_mul_left _ rp.le
  change (r:ℝ)*((n:ℝ)*c)<r*(E*E).trace.re
  unfold t at v
  linarith only [v.2]
