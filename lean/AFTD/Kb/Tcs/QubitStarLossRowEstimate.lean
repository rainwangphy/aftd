import AFTD.Prelude
import AFTD.Kb.Tcs.QubitTracelessFrameHilbertSchmidtBessel
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G

/-!
# qubit_star_loss_row_estimate

Topic: quantum   Node: 79befde6b516

Provenance: helper lemma. OP-3544, IN-2261. Theorem 1 and equations (3) and (7) of arXiv:2612.14414 give a zero-loss guarantee for at most n−2 Hermitian matrices and use local variations of the loss. The paper does not give the worst loss at a local minimum in the critical dimension. Companion estimates for the critical local minima result. Experiment 67078.

In dimension m+2, use the normalized diagonal contrast (0,−m,1,…,1) and m normalized real links from the first level to each of the last m levels. For an orthonormal frame with first two squared row norms p,q, the loss is at least m/(2m+2)+(1−p)(q−m/(m+1))+((1−p)−(m+1)(1−q))²/(2m(m+1)).
-/

namespace QSpur
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
abbrev Row := Fin 2 → ℂ
def outer (x y : Row) : Two := Matrix.of fun i j => conj (x i) * y j
def rho (x : Row) := normSq (x 0) + normSq (x 1)
def corr (x y : Row) := conj (x 0)*y 0 + conj (x 1)*y 1
def detR (x y : Row) := x 0*y 1 - x 1*y 0

lemma gram_det (x y : Row) : normSq (detR x y) = rho x * rho y - normSq (corr x y) := by
  simp only [rho,detR,corr,normSq_apply,add_im,add_re,sub_re,sub_im,mul_re,mul_im,conj_re,conj_im]
  ring

lemma out_h (x y : Row) : (outer x y)ᴴ = outer y x := by ext; simp [outer,mul_comm]
lemma out_tr (x : Row) : (outer x x).trace = (rho x : ℂ) := by
  simp [rho,Matrix.trace,Fin.sum_univ_two,outer,normSq_eq_conj_mul_self]

lemma loss_form (X : Two) (h : Xᴴ=X) :
    loss X = (X.trace^2/2 - 2*(X 0 0*X 1 1-X 0 1*X 1 0)).re := by
  apply Complex.ofReal_injective
  have r := en_trace (tl X)
  rw [tl_herm _ h] at r
  have q : (loss X:ℂ) = X.trace^2/2 - 2*(X 0 0*X 1 1-X 0 1*X 1 0) := by
    rw [loss,r]
    norm_num [tl,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  rw [← q]
  simp

lemma link_bound (x y : Row) :
    2 * normSq (detR x y) ≤ loss (outer x y + outer y x) := by
  rw [loss_form _ (by simp only [conjTranspose_add,out_h,add_comm])]
  have hd : (outer x y+outer y x) 0 0 * (outer x y+outer y x) 1 1 -
      (outer x y+outer y x) 0 1 * (outer x y+outer y x) 1 0 =
      -(normSq (detR x y):ℂ) := by
    simp only [outer, Matrix.add_apply, of_apply, detR, normSq_eq_conj_mul_self,map_sub,map_mul]
    ring
  have hr : (outer x y + outer y x).trace = ((2 * (corr x y).re:ℝ):ℂ) := by
    rw [← Complex.add_conj]
    simp [Matrix.trace,Fin.sum_univ_two,outer,corr]
    <;> ring
  rw [hd,hr]
  norm_num [sq,Complex.mul_re,Complex.mul_im]
  <;> nlinarith [sq_nonneg (corr x y).re]

lemma contrast_loss (a : ℝ) (x y : Row) :
    ((a * rho y - rho x)^2)/2 + 2*a*normSq (corr x y) =
      loss ((1:Two) - outer x x - (a:ℂ) • outer y y) := by
  let V := outer x x + (a:ℂ) • outer y y
  have rm : tl ((1:Two) - outer x x - (a:ℂ) • outer y y) = (-1:ℂ) • tl V := by
    rw [← tl_smul,← sub_add_eq_sub_sub]
    change tl (1-V) = _
    rw [sub_eq_add_neg,tl_add]
    have hz : tl 1 = 0 := by simpa using tl_zero 1
    simp [hz]
  rw [loss,rm,en_cmul]
  have hz : normSq (-1) = 1 := by simp
  rw [hz,one_mul,← loss,loss_form V (by simp [V,out_h])]
  have hd : V 0 0 * V 1 1 - V 0 1 * V 1 0 = (a:ℂ) * normSq (detR x y) := by
    simp only [V,outer, Matrix.add_apply, of_apply, Matrix.smul_apply,smul_eq_mul,detR,
      normSq_eq_conj_mul_self,map_sub,map_mul]
    ring
  have tr : V.trace = (↑(rho x + a*rho y):ℂ) := by
    unfold V
    rw [Matrix.trace_add,Matrix.trace_smul,out_tr,out_tr]
    simp
  rw [hd,tr,gram_det]
  norm_num [sq,Complex.mul_re,Complex.mul_im]
  <;> ring

lemma rho_trace (x : Row) (H : Two) :
    ((outer x x * H).trace).re =
    ((conj (x 0)*x 0*H 0 0+conj (x 0)*x 1*H 1 0)+
      (conj (x 1)*x 0*H 0 1+conj (x 1)*x 1*H 1 1)).re := by
  simp [Matrix.trace,Fin.sum_univ_two,Matrix.mul_apply,outer]

def massPair (x : Row) (H : Two) := rho x * H.trace.re - (outer x x * H).trace.re

lemma pair_out (x y : Row) : massPair x (outer y y) = normSq (detR x y) := by
  rw [massPair,out_tr,ofReal_re,gram_det]
  have he : (outer x x * outer y y).trace = (normSq (corr x y) : ℂ) := by
    simp only [Matrix.trace,diag_apply,Fin.sum_univ_two,Matrix.mul_apply,outer,of_apply,
      corr, normSq_eq_conj_mul_self,map_add,map_mul,starRingEnd_self_apply]
    ring
  rw [he,ofReal_re]

variable {m : ℕ}
lemma det_sum (x y : Row) (z : Fin m → Row)
    (hh : outer x x + outer y y + ∑ i, outer (z i) (z i) = 1) :
    ∑ i, normSq (detR x (z i)) = rho x * (1-rho y) + normSq (corr x y) := by
  have g : massPair x (outer x x + outer y y + ∑ i, outer (z i) (z i)) =
      massPair x (outer x x) + massPair x (outer y y) + ∑ i, massPair x (outer (z i) (z i)) := by
    simp only [massPair,Matrix.trace_add,Matrix.trace_sum,Matrix.mul_add,Matrix.mul_sum,add_re,
      re_sum,mul_add,mul_sum,Finset.sum_sub_distrib]
    ring
  rw [hh,pair_out,pair_out] at g
  simp only [pair_out] at g
  have e : detR x x = 0 := by unfold detR; ring
  have q : massPair x 1 = rho x := by simp [massPair,out_tr]; ring
  rw [e,map_zero,q,gram_det] at g
  linarith only [g]

lemma rho_nn (x : Row) : 0 ≤ rho x := add_nonneg (normSq_nonneg _) (normSq_nonneg _)
end
end QSpur

namespace QSpur
open Matrix Complex Finset Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ}
abbrev Pos (m : ℕ) := Fin (m+2)
abbrev Big (m : ℕ) := Matrix (Pos m) (Pos m) ℂ
def hole (m : ℕ) : Pos m := (0 : Fin (m+1)).succ
def atTail (i : Fin m) : Pos m := i.succ.succ
def diagC (m : ℕ) : Big m :=
  1 - Matrix.single 0 0 1 - ((m:ℂ)+1) • Matrix.single (hole m) (hole m) 1
def link (i : Fin m) : Big m := Matrix.single 0 (atTail i) 1 + Matrix.single (atTail i) 0 1
def scaleD (m : ℕ) : ℂ := (Real.sqrt (1/((m:ℝ)*(m+1))) : ℂ)
def scaleL : ℂ := (Real.sqrt (1/2) : ℂ)
def family (m : ℕ) : Fin (m+1) → Big m :=
  Fin.cases (scaleD m • diagC m) (fun i => scaleL • link i)

lemma hermStar (i : Fin (m+1)) : (family m i).IsHermitian := by
  change (family m i)ᴴ = family m i
  cases i using Fin.cases <;> simp [family,scaleD,scaleL,diagC,link,add_comm]
lemma trD (m : ℕ) : (diagC m).trace = 0 := by
  simp [diagC,Pos]
  <;> ring
lemma trStar (i : Fin (m+1)) : (family m i).trace = 0 := by
  cases i using Fin.cases <;> simp [family,trD,link, atTail, Ne.symm (Fin.succ_ne_zero _)]

lemma dd (m : ℕ) : (diagC m * diagC m).trace = (m:ℂ)*(m+1) := by
  have x : diagC m 0 0 = 0 := by simp [diagC,hole,Matrix.single]
  have y : diagC m (hole m) (hole m) = -(m:ℂ) := by simp [diagC,hole,Matrix.single]
  calc
    _ = (diagC m).trace - diagC m 0 0 - ((m:ℂ)+1) * diagC m (hole m) (hole m) := by
      conv_lhs => arg 1; lhs; unfold diagC
      simp only [Matrix.sub_mul,Matrix.smul_mul, Matrix.one_mul,Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_single_mul,smul_eq_mul,one_mul]
    _ = _ := by rw [trD,x,y]; ring

lemma ld (i : Fin m) : (link i * diagC m).trace = 0 := by
  rw [link, Matrix.add_mul, Matrix.trace_add, Matrix.trace_single_mul, Matrix.trace_single_mul]
  simp [diagC,atTail,hole,Matrix.single,Matrix.one_apply,Ne.symm (Fin.succ_ne_zero _)]

lemma ll (i j : Fin m) : (link i * link j).trace = if i=j then 2 else 0 := by
  conv_lhs => arg 1; lhs; unfold link
  rw [Matrix.add_mul,Matrix.trace_add,Matrix.trace_single_mul,Matrix.trace_single_mul]
  by_cases e : i = j
  · subst j; simp [link,atTail,Matrix.single]; norm_num
  · simp [link,atTail,Matrix.single,e,Ne.symm e]

lemma scaleDe (m : ℕ) : scaleD m ^ 2 = (1:ℂ)/((m:ℂ)*(m+1)) := by
  rw [scaleD,← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
  push_cast
  rfl
lemma scaleLe : scaleL ^ 2 = (1:ℂ)/2 := by
  rw [scaleL,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

lemma gramStar (hm : 0< m) (i j : Fin (m+1)) :
    (family m i * family m j).trace = if i=j then 1 else 0 := by
  have z : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have p : (m:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
  have hdl (k : Fin m) : (diagC m * link k).trace = 0 := by
    rw [Matrix.trace_mul_comm,ld]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [family,Fin.cases_zero,Fin.cases_succ, Matrix.smul_mul,Matrix.mul_smul,
      Matrix.trace_smul,smul_eq_mul,dd,ld,hdl,ll]
  · rw [← mul_assoc,← sq,scaleDe]
    rw [one_div,inv_mul_cancel₀ (mul_ne_zero z p),if_pos trivial]
  · simp [Ne.symm (Fin.succ_ne_zero _)]
  · simp
  · rw [← mul_assoc,← sq,scaleLe]
    simp only [Fin.succ_inj]; split_ifs <;> norm_num

lemma comp_single {n : ℕ} (Q : Plane n) (i j : Fin n) :
    Qᴴ * Matrix.single i j (1:ℂ) * Q = outer (Q i) (Q j) := by
  ext a b
  simp [outer,Matrix.mul_apply,Matrix.single,ite_and]

lemma compD (Q : Plane (m+2)) (h : Qᴴ*Q=1) :
    Qᴴ * diagC m * Q = 1 - outer (Q 0) (Q 0) - ((m:ℂ)+1) • outer (Q (hole m)) (Q (hole m)) := by
  simp only [diagC,Matrix.mul_sub,Matrix.mul_one, Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul,
    h,comp_single]
lemma compL (Q : Plane (m+2)) (j : Fin m) :
    Qᴴ * link j * Q = outer (Q 0) (Q (atTail j)) + outer (Q (atTail j)) (Q 0) := by
  simp only [link,Matrix.mul_add,Matrix.add_mul,comp_single]

lemma loss_star (Q : Plane (m+2)) (h : Qᴴ * Q = 1) :
    qubit_compression_loss (family m) Q =
    loss (1 - outer (Q 0) (Q 0) - ((m:ℂ)+1) • outer (Q (hole m)) (Q (hole m))) /
      ((m:ℝ)*(m+1)) +
    (∑ i, loss (outer (Q 0) (Q (atTail i)) + outer (Q (atTail i)) (Q 0)))/2 := by
  have a : normSq (scaleD m) = 1/((m:ℝ)*(m+1)) := by
    simp only [scaleD,normSq_ofReal,← pow_two,Real.sq_sqrt (by positivity : (0:ℝ)≤1/((m:ℝ)*(m+1)))]
  have b : normSq scaleL = 1/2 := by
    simp only [scaleL,normSq_ofReal,← pow_two,Real.sq_sqrt (by norm_num : (0:ℝ)≤1/2)]
  rw [asSum,Fin.sum_univ_succ]
  simp only [family,Fin.cases_zero,Fin.cases_succ,Matrix.mul_smul,Matrix.smul_mul,compD Q h,
    compL,loss_smul,a,b,← mul_sum]
  ring
lemma complete (Q : Plane (m+2)) (h : Qᴴ * Q = 1) :
    outer (Q 0) (Q 0) + outer (Q (hole m)) (Q (hole m)) +
      ∑ i, outer (Q (atTail i)) (Q (atTail i)) = 1 := by
  rw [← h]
  ext i j
  simp [Matrix.sum_apply,Matrix.mul_apply,outer,Fin.sum_univ_succ,hole,atTail,add_assoc]
end
end QSpur

namespace QSpur
open Matrix Complex Finset Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
variable {n m : ℕ}

lemma pMass (Q : Plane n) (i : Fin n) : (Q*Qᴴ) i i = (rho (Q i) : ℂ) := by
  simp [rho,Matrix.mul_apply,Fin.sum_univ_two,normSq_eq_conj_mul_self,mul_comm]

lemma rho_le (Q : Plane n) (h : Qᴴ*Q=1) (i : Fin n) : rho (Q i) ≤ 1 := by
  let P := Q*Qᴴ
  have hP : Pᴴ * P = P := by
    unfold P
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc Qᴴ Q Qᴴ, h, Matrix.one_mul]
  have ht : ∑ j, normSq (P j i) = rho (Q i) := by
    apply Complex.ofReal_injective
    rw [← pMass]
    have he := congrArg (fun X => X i i) hP
    simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def] at he
    simpa only [ofReal_sum,normSq_eq_conj_mul_self] using he
  have q := single_le_sum (f := fun j => normSq (P j i)) (fun j _ => normSq_nonneg _) (mem_univ i)
  rw [ht,show P i i = _ from pMass Q i,normSq_ofReal] at q
  nlinarith [sq_nonneg (rho (Q i)-1)]

def firstPlane (i j : Fin n) : Plane n := Matrix.single i 0 1 + Matrix.single j 1 1
lemma plane_ok (i j : Fin n) (h : i≠j) : (firstPlane i j)ᴴ * firstPlane i j = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [firstPlane,Matrix.mul_apply,Matrix.single,h,h.symm,ite_and]

lemma proj (i j : Fin n) :
    firstPlane i j * (firstPlane i j)ᴴ = Matrix.single i i 1 + Matrix.single j j 1 := by
  ext a b
  simp [firstPlane,Matrix.mul_apply,Matrix.single, Fin.sum_univ_two,ite_and]
  split_ifs <;> rfl

lemma gap (i j : Fin n) (e : i≠j) (Q : Plane n) (h : Qᴴ*Q=1)
    (hp : Q*Qᴴ ≠ firstPlane i j * (firstPlane i j)ᴴ) :
    rho (Q i) + rho (Q j) < 2 := by
  have two (R : Plane n) (hr : Rᴴ*R=1) : en (R*Rᴴ) = 2 := by
    unfold en dotR
    rw [conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc Rᴴ R Rᴴ,hr, Matrix.one_mul]
    rw [Matrix.trace_mul_comm,hr]
    norm_num
  have gl := en_pos _ (sub_ne_zero.mpr (Ne.symm hp))
  rw [en_sub, two _ (plane_ok i j e),two _ h] at gl
  have dh : dotR (firstPlane i j * (firstPlane i j)ᴴ) (Q*Qᴴ) = rho (Q i) + rho (Q j) := by
    rw [dotR,conjTranspose_mul,conjTranspose_conjTranspose,proj,Matrix.add_mul,
      Matrix.trace_add,Matrix.trace_single_mul,Matrix.trace_single_mul,pMass,pMass]
    simp
  linarith

def base (m : ℕ) := (m:ℝ)/(2*(m+1))

lemma point (Q : Plane (m+2)) (h : Qᴴ*Q=1) (hm : 0< m) :
    let p := rho (Q 0)
    let q := rho (Q (hole m))
    base m + (1-p)*(q-(m:ℝ)/(m+1)) +
      ((1-p)-((m:ℝ)+1)*(1-q))^2/(2*m*(m+1)) ≤ qubit_compression_loss (family m) Q := by
  dsimp only
  have dp : (0:ℝ)< m := by exact_mod_cast hm
  have k := det_sum (Q 0) (Q (hole m)) (fun j => Q (atTail j)) (complete Q h)
  have q := sum_le_sum (s := univ) (fun j _ => link_bound (Q 0) (Q (atTail j)))
  rw [← mul_sum,k] at q
  have t := contrast_loss ((m:ℝ)+1) (Q 0) (Q (hole m))
  rw [ofReal_add,ofReal_one,ofReal_natCast] at t
  have nn := normSq_nonneg (corr (Q 0) (Q (hole m)))
  have lo : ((m+1)*rho (Q (hole m))-rho (Q 0))^2/2 ≤
      loss (1-outer (Q 0) (Q 0)-((m:ℂ)+1) • outer (Q (hole m)) (Q (hole m))) := by
    rw [← t]
    exact le_add_of_nonneg_right (by positivity)
  rw [loss_star Q h]
  calc
    _ = (((m:ℝ)+1)*rho (Q (hole m))-rho (Q 0))^2/2/((m:ℝ)*(m+1)) +
        rho (Q 0) * (1-rho (Q (hole m))) := by
      unfold base
      field_simp
      ring
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right lo (by positivity)) (by linarith only [q,nn])

lemma strict_star (Q : Plane (m+2)) (h : Qᴴ*Q=1) (hm : 0< m)
    (hy : (m:ℝ)/(m+1) < rho (Q (hole m)))
    (hne : Q*Qᴴ ≠ firstPlane 0 (hole m) * (firstPlane 0 (hole m))ᴴ) :
    base m < qubit_compression_loss (family m) Q := by
  have e := gap 0 (hole m) (by simp [hole]) Q h hne
  have d : (0:ℝ)< m := by exact_mod_cast hm
  apply lt_of_lt_of_le _ (point Q h hm)
  rcases (rho_le Q h 0).eq_or_lt with hp|hp
  · rw [hp] at e ⊢
    have v : 0 < 1 - rho (Q (hole m)) := by linarith
    have ne : 1-(1:ℝ)-((m:ℝ)+1)*(1-rho (Q (hole m))) ≠ 0 := by
      rw [sub_self,zero_sub]; exact neg_ne_zero.mpr (by positivity)
    rw [sub_self] at ne
    rw [sub_self,zero_mul,add_zero]
    exact lt_add_of_pos_right _ (div_pos (sq_pos_of_ne_zero ne) (by positivity))
  · exact lt_add_of_lt_of_nonneg (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hp)
      (sub_pos.mpr hy))) (by positivity)
end
end QSpur

theorem qubit_star_loss_row_estimate {m : ℕ} (Q : Matrix (Fin (m+2)) (Fin 2) ℂ) (h : Q.conjTranspose*Q=1) (hm : 0< m) :
    let p := QSpur.rho (Q 0)
    let q := QSpur.rho (Q (QSpur.hole m))
    QSpur.base m + (1-p)*(q-(m:ℝ)/(m+1)) +
      ((1-p)-((m:ℝ)+1)*(1-q))^2/(2*m*(m+1)) ≤ qubit_compression_loss (QSpur.family m) Q := by exact QSpur.point Q h hm
