import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLossStrictNearDiagonal
import AFTD.Kb.Tcs.RCLikeInstOrderClosed
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.C

/-!
# qubit_minimum_diagonal_isotropic_variation

Topic: quantum   Node: 1174dd34e4b1

Provenance: helper lemma. OP-3544, motivated by the loss in arXiv:2612.14414, equation (3). IN-2217. Experiments 66794–96, 66798–99, 66805 and 66806.

Suppose the standard basis minimizes total squared diagonal energy D for n−1 traceless Hermitian matrices A of size n. Take any finite family of Hermitian matrices V such that at each position i their i-th columns have outer products summing to the projection onto the coordinate complement of i. Then twice the sum over A,V,i of Im((AV)ᵢᵢ)² is at least nD.
-/

namespace QIsotropic
open Matrix Complex Finset Filter Topology
open scoped ComplexConjugate ComplexOrder MatrixOrder
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
variable {n : ℕ}
local notation "Sq" => Matrix (Fin n) (Fin n) ℂ
local notation "Fam" => Fin (n-1) → Sq


def den (C : Sq) (t : ℝ) := (1:Sq) - (t:ℂ) • C
def first (C : Sq) (t : ℝ) := (C+C)*(den C t)⁻¹
def second (C : Sq) (t : ℝ) := (C+C)*C*(den C t)⁻¹
def path (C : Sq) (t : ℝ) := (1:Sq) + (t:ℂ) • first C t

lemma denUnit (C : Sq) (h : Cᴴ = -C) (t : ℝ) : IsUnit (den C t).det := by
  have he : (den C t)ᴴ * den C t = 1 + ((t:ℂ) • C)ᴴ*((t:ℂ) • C) := by
    simp only [den,conjTranspose_sub,conjTranspose_one,conjTranspose_smul,Complex.star_def,
      conj_ofReal,h,smul_neg,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,
      Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,Matrix.neg_mul,Matrix.mul_neg]
    abel
  have p := PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self ((t:ℂ) • C))
  rw [← he] at p
  have e := (Matrix.isUnit_iff_isUnit_det _).mp p.isUnit
  rw [det_mul] at e
  exact isUnit_of_mul_isUnit_right e

lemma unit (C : Sq) (h : Cᴴ = -C) (t : ℝ) : (path C t)ᴴ * path C t = 1 := by
  have e := denUnit C h t
  have f : path C t * den C t = (1:Sq) + (t:ℂ) • C := by
    rw [path,Matrix.add_mul, Matrix.one_mul,Matrix.smul_mul,first,Matrix.mul_assoc,
      nonsing_inv_mul _ e,Matrix.mul_one,den,smul_add]
    abel
  have p : (path C t * den C t)ᴴ * (path C t * den C t) = (den C t)ᴴ * den C t := by
    rw [f]
    simp only [den,conjTranspose_add,conjTranspose_sub,conjTranspose_smul,conjTranspose_one,
      Complex.star_def,conj_ofReal,h,smul_neg,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,
      Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,Matrix.neg_mul,Matrix.mul_neg]
    abel
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (path C t)ᴴ] at p
  have g := congrArg (fun X => ((den C t)⁻¹)ᴴ * X * (den C t)⁻¹) p
  have d : ((den C t)⁻¹)ᴴ * (den C t)ᴴ = 1 := by
    rw [← conjTranspose_mul,mul_nonsing_inv _ e,conjTranspose_one]
  change _ * ((den C t)ᴴ * (((path C t)ᴴ * path C t) * den C t)) * _ = _ at g
  rw [← Matrix.mul_assoc,d,Matrix.one_mul,Matrix.mul_assoc, mul_nonsing_inv _ e,Matrix.mul_one,
     ← Matrix.mul_assoc,d,Matrix.one_mul,mul_nonsing_inv _ e] at g
  exact g

lemma firstEq (C : Sq) (h : Cᴴ = -C) (t : ℝ) :
    first C t = C+C + (t:ℂ) • second C t := by
  have e := mul_nonsing_inv _ (denUnit C h t)
  have g := congrArg (fun Z => (C+C)*Z) e
  change (C+C)*(den C t*(den C t)⁻¹) = (C+C)*1 at g
  rw [← Matrix.mul_assoc,Matrix.mul_one,show (C+C)*den C t =
    (C+C)-(t:ℂ) • ((C+C)*C) by rw [den,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul],
    Matrix.sub_mul,Matrix.smul_mul] at g
  exact (sub_eq_iff_eq_add.mp g)

def delta (C A : Sq) := (C+C)ᴴ*A + A*(C+C)
def err (C A : Sq) (t : ℝ) :=
  (second C t)ᴴ*A + A*second C t + (first C t)ᴴ*A*first C t

lemma expand (C A : Sq) (h : Cᴴ = -C) (t : ℝ) :
    (path C t)ᴴ*A*path C t =
     A + (t:ℂ) • delta C A + (t:ℂ)^2 • err C A t := by
  have e : (path C t)ᴴ*A*path C t =
      A + (t:ℂ) • ((first C t)ᴴ*A + A*first C t) + (t:ℂ)^2 • ((first C t)ᴴ*A*first C t) := by
    simp only [path,conjTranspose_add,conjTranspose_one,conjTranspose_smul,Complex.star_def,
      conj_ofReal, Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,smul_smul,smul_add,sq]
    abel
  have b : (first C t)ᴴ*A+A*first C t = delta C A+(t:ℂ) • ((second C t)ᴴ*A + A*second C t) := by
    rw [firstEq C h]
    simp only [delta,conjTranspose_add,conjTranspose_smul,Complex.star_def,conj_ofReal,
      Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_add]
    abel
  rw [e,b,err,smul_add,smul_smul, ← sq]
  simp only [smul_add]
  abel


def cross (z w : ℂ) : ℝ := 2*(conj z*w).re
lemma cross_sum {ι : Type} [Fintype ι] (z : ℂ) (w : ι → ℂ) :
    ∑ k, cross z (w k) = cross z (∑ k, w k) := by
  simp only [cross,← Finset.mul_sum,← Complex.re_sum]

lemma sqDev (z d b : ℂ) (t : ℝ) :
    normSq (z+(t:ℂ)*d+(t:ℂ)^2*b) = normSq z + t*cross z d +
      t^2*(cross z b + normSq (d+(t:ℂ)*b)) := by
  simp only [cross, normSq_apply,sq,add_re,add_im,mul_re,mul_im,
    ofReal_re,ofReal_im,conj_im,conj_re]
  ring

def linear (C : Sq) (A : Fam) :=
  ∑ a, ∑ i, cross (A a i i) (delta C (A a) i i)
def quad (C : Sq) (A : Fam) (t : ℝ) :=
  ∑ a, ∑ i, (cross (A a i i) (err C (A a) t i i) +
    normSq (delta C (A a) i i + (t:ℂ)*err C (A a) t i i))

lemma change (C : Sq) (A : Fam) (h : Cᴴ = -C) (t : ℝ) :
    QFlat.diagMass (QFlat.changeBasis A (path C t)) =
    QFlat.diagMass A + t * linear C A + t^2 * quad C A t := by
  unfold QFlat.diagMass QFlat.changeBasis linear quad
  simp only [expand C _ h,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    sqDev,sum_add_distrib,← Finset.mul_sum]

def core (C A Z : Sq) :=
    ((C+C)*C*Z)ᴴ*A + A*((C+C)*C*Z) + ((C+C)*Z)ᴴ*A*((C+C)*Z)

lemma cCore (C A : Sq) : Continuous (core C A) := by
  have c₁ : Continuous (fun Z : Sq => (C+C)*Z) := continuous_const.mul continuous_id
  have c₂ : Continuous (fun Z : Sq => (C+C)*C*Z) := continuous_const.mul continuous_id
  exact ((c₂.matrix_conjTranspose.mul (continuous_const (y:=A))).add
    ((continuous_const (y:=A)).mul c₂)).add
    ((c₁.matrix_conjTranspose.mul (continuous_const (y:=A))).mul c₁)

def aux (C : Sq) (A : Fam) (p : ℝ × Sq) :=
  ∑ a, ∑ i, (cross (A a i i) (core C (A a) p.2 i i) +
    normSq (delta C (A a) i i + (p.1:ℂ)*core C (A a) p.2 i i))

lemma cAux (C : Sq) (A : Fam) : Continuous (aux C A) := by
  unfold aux
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun i _ => ?_
  have e : Continuous (fun p : ℝ × Sq => core C (A a) p.2 i i) :=
    ((cCore C (A a)).comp continuous_snd).matrix_elem i i
  unfold cross
  refine Continuous.add ?_ ?_
  · apply Continuous.mul continuous_const
    exact Complex.continuous_re.comp (continuous_const.mul e)
  · exact Complex.continuous_normSq.comp (continuous_const.add
        ((Complex.continuous_ofReal.comp continuous_fst).mul e))

lemma cont (C : Sq) (A : Fam) : ContinuousAt (quad C A) 0 := by
  have hm : ContinuousAt (fun t => (den C t)⁻¹) 0 := by
    have e : ContinuousAt (den C) 0 := by unfold den; fun_prop
    apply (continuousAt_matrix_inv (den C 0) _).comp e
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (by simp [den])
  let f : ℝ → ℝ × Sq := fun t => (t,(den C t)⁻¹)
  have g : ContinuousAt f 0 := continuousAt_id.prodMk hm
  have e : quad C A = aux C A ∘ f := by rfl
  rw [e]
  exact (cAux C A).continuousAt.comp g

lemma minimum (C : Sq) (A : Fam) (h : Cᴴ = -C)
    (hm : ∀ U : Sq, Uᴴ*U=1 → QFlat.diagMass A ≤ QFlat.diagMass (QFlat.changeBasis A U)) :
    0 ≤ quad C A 0 := by
  have e (t : ℝ) := hm _ (unit C h t)
  simp_rw [change C A h] at e
  have g : ContinuousAt (fun t : ℝ => quad C A t + quad C A (-t)) 0 := by
    have c : ContinuousAt (quad C A) (- (0:ℝ)) := by simpa using cont C A
    exact (cont C A).add (c.comp (continuousAt_id.neg))
  have k : 0 ≤ quad C A 0 + quad C A (-0) := by
    apply ge_of_tendsto (g.continuousWithinAt (s:={0}ᶜ) : Tendsto _ _ _)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have nt : t ≠ 0 := ht
    apply nonneg_of_mul_nonneg_right _ (show 0 < t^2 by positivity)
    linarith only [e t,e (-t)]
  simpa using (show 0 ≤ quad C A 0 by rw [neg_zero] at k; linarith)


lemma skew (V : Sq) (h : V.IsHermitian) : (I • V)ᴴ = -(I • V) := by
  rw [conjTranspose_smul,h.eq,Complex.star_def,conj_I,neg_smul]

lemma dSq (V A : Sq) (h : V.IsHermitian) (ha : A.IsHermitian) (i : Fin n) :
    normSq (delta (I • V) A i i) = 16 * ((A*V) i i).im^2 := by
  have e : (V*A) i i = conj ((A*V) i i) := by
    rw [← Complex.star_def, ← conjTranspose_apply,conjTranspose_mul,h.eq,ha.eq]
  simp only [delta,conjTranspose_add,skew _ h,Matrix.add_mul,Matrix.mul_add,
    Matrix.neg_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_apply, Matrix.neg_apply,
    Matrix.smul_apply,smul_eq_mul,e,normSq_apply,add_re,add_im,neg_re,neg_im,
    I_mul_re,I_mul_im,conj_re,conj_im]
  ring

lemma err0 (V A : Sq) (h : V.IsHermitian) :
    err (I • V) A 0 = (4:ℂ) • (V*A*V) - (2:ℂ) • (V*V*A) - (2:ℂ) • (A*(V*V)) := by
  have d : den (I • V) 0 = 1 := by simp [den]
  simp only [err,second,first,d,inv_one,Matrix.mul_one,conjTranspose_mul,conjTranspose_add,
    skew _ h,Matrix.add_mul,Matrix.mul_add,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,I_mul_I,neg_smul,one_smul]
  simp only [Matrix.neg_mul, Matrix.mul_neg]
  ext i j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply]
  ring

variable {m : ℕ} (V : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (cov : ∀ i j l, (∑ k, V k j i * V k i l) =
      (1 : Matrix (Fin n) (Fin n) ℂ) j l - Matrix.single i i (1:ℂ) j l)

include cov in
lemma square : ∑ k, V k * V k = ((n:ℂ)-1) • (1:Sq) := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [cov,Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Matrix.single_apply, Matrix.one_apply]
  by_cases h : i=j
  · subst j
    simp [sub_mul]
  · simp [h,show ∀ k, ¬(k=i ∧ k=j) from fun k e => h (e.1.symm.trans e.2),
      show ∀ k, ¬(i=k ∧ j=k) from fun k e => h (e.1.trans e.2.symm)]

include cov in
lemma sandwich (A : Sq) (i : Fin n) :
    ∑ k, (V k*A*V k) i i = A.trace - A i i := by
  have g (k : Fin m) : (V k*A*V k) i i =
      ∑ j, ∑ l, (V k j i * V k i l) * A l j := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    ring
  simp_rw [g]
  rw [sum_comm]
  have e (j : Fin n) : ∑ k, ∑ l, V k j i * V k i l * A l j =
      A j j - if j=i then A j j else 0 := by
    rw [sum_comm]
    simp only [← Finset.sum_mul,cov,sub_mul,Finset.sum_sub_distrib,Matrix.one_apply,
      Matrix.single_apply,ite_mul,one_mul,zero_mul]
    by_cases h : j=i
    · subst j
      simp
    · simp [h, Ne.symm h]
  simp only [e,Finset.sum_sub_distrib,Finset.sum_ite_eq', Finset.mem_univ,
    if_true,Matrix.trace,Matrix.diag_apply]

include cov in
lemma sumErr (A : Sq) (h0 : A.trace = 0) (hv : ∀ k, (V k).IsHermitian) (i : Fin n) :
    (∑ k, err (I • V k) A 0 i i) = -4*(n:ℂ)*A i i := by
  have b : (∑ k, (V k*V k*A) i i) = ((n:ℂ)-1)*A i i := by
    rw [← Matrix.sum_apply (g:=fun k => V k*V k*A), ← Finset.sum_mul, square V cov, Matrix.smul_mul,
      Matrix.one_mul,Matrix.smul_apply,smul_eq_mul]
  have c : (∑ k, (A*(V k*V k)) i i) = ((n:ℂ)-1)*A i i := by
    rw [← Matrix.sum_apply (g:=fun k => A*(V k*V k)), ← Finset.mul_sum, square V cov, Matrix.mul_smul,
      Matrix.mul_one,Matrix.smul_apply,smul_eq_mul]
  simp only [fun k => err0 (V k) A (hv k),Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, sandwich V cov A i,b,c,h0]
  ring


include cov in
lemma sumQuad (A : Fam) (h : ∀ a, (A a).IsHermitian) (h0 : ∀ a, (A a).trace = 0)
    (hv : ∀ k, (V k).IsHermitian) :
    ∑ k, quad (I • V k) A 0 =
      -8*(n:ℝ)*QFlat.diagMass A + 16 * ∑ k, ∑ a, ∑ i, ((A a * V k) i i).im ^ 2 := by
  have p (a : Fin (n-1)) (i : Fin n) :
      ∑ k, cross (A a i i) (err (I • V k) (A a) 0 i i) =
      -8*(n:ℝ)*normSq (A a i i) := by
    rw [cross_sum,sumErr V cov _ (h0 a) hv]
    simp only [cross, normSq_apply, mul_re, mul_im, neg_re, neg_im, natCast_re, natCast_im,
      conj_im, conj_re]
    norm_num
    ring
  simp only [quad,ofReal_zero,zero_mul,add_zero,fun k a => dSq (V k) (A a) (hv k) (h a),
    Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  unfold QFlat.diagMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp only [p,← Finset.mul_sum]

end
end QIsotropic

theorem qubit_minimum_diagonal_isotropic_variation {n m : ℕ}
    (A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ a, (A a).IsHermitian) (h0 : ∀ a, (A a).trace = 0)
    (hm : ∀ U : Matrix (Fin n) (Fin n) ℂ, U.conjTranspose * U = 1 →
      QFlat.diagMass A ≤ QFlat.diagMass (QFlat.changeBasis A U))
    (V : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hv : ∀ k, (V k).IsHermitian)
    (cov : ∀ i j l, (∑ k, V k j i * V k i l) =
      (1 : Matrix (Fin n) (Fin n) ℂ) j l - Matrix.single i i (1:ℂ) j l) :
    (n:ℝ) * QFlat.diagMass A ≤ 2 * ∑ k, ∑ a, ∑ i, ((A a * V k) i i).im ^ 2 := by
  have g := Finset.sum_nonneg (s:=Finset.univ)
    (fun k _ => QIsotropic.minimum (Complex.I • V k) A (QIsotropic.skew _ (hv k)) hm)
  rw [QIsotropic.sumQuad V cov A h h0 hv] at g
  linarith only [g]
