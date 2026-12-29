import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableSingleCodeAdditiveGap
import AFTD.Kb.Tcs.FlatObservableSingleCodeSpectralFloor
import AFTD.Kb.Tcs.FlatObservableFamilyCovariance
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.FlatObservableTripleEnergy
import AFTD.Kb.Tcs.FlatObservableUnitarySymmetryTrace
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy

/-!
# flat_observable_residual_stability

Topic: quantum   Node: 568c20c43439

Provenance: original. Related work: Original, OP-4066. Orthogonal complements of the known columns of one scalar code have small dimension. The polarization identity gives the map G on that complement. Compare the general gate fidelity criterion in https://arxiv.org/abs/1102.0948 which concerns equal fidelities without a quantitative inverse on these subspaces.

Let r,m,l,n,p be natural numbers with p≤n, and c,d real numbers with 0<d≤c≤1/4096 and nc≤1. Let A and B consist respectively of m and l traceless Hermitian r by r complex matrices with the trace of each within-list product equal to the Kronecker delta. For every complex column x of length r assume that the sum of (xᴴ A_i x)² equals c times (xᴴ x)², and the sum of (xᴴ B_i x)² equals d times (xᴴ x)². Let Y and Z consist respectively of n and p arbitrary complex r by r matrices, orthonormal within each list for the Hilbert–Schmidt inner product. Assume Y_i = ∑_j tr(A_j Y_i) A_j and Z_i = ∑_j tr(B_j Z_i) B_j for each respective index i. For a list U set P_U(X)=∑_j tr(U_jᴴ X) U_j and G_U(X)=P_U(X)+∑_j U_j X U_jᴴ. Then the sum over i of the squared Hilbert–Schmidt norms of Y_i−P_Z(Y_i) is at least n−p and is at most 90 times the sum over i of the squared Hilbert–Schmidt norms of G_Y(Y_i)−G_Z(Y_i).
-/

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatRec
noncomputable section
open QUniform FlatAction FlatCov
set_option maxHeartbeats 2400000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
variable {r m n p : ℕ} {A : Fam r m} {Y Z U V : Fam r n} {c : ℝ}
def ortho (Y : Fam r n) := ∀ i j, ((Y i)ᴴ * Y j).trace = if i=j then 1 else 0
def proj (Y : Fam r n) (T : Mat r) : Mat r := ∑ i, ((Y i)ᴴ * T).trace • Y i
def resid (Y : Fam r n) (Z : Fam r p) : Fam r n := fun i => Y i - proj Z (Y i)
def contract (Y U : Fam r n) (T : Mat r) : Mat r := ∑ i, Y i * T * (U i)ᴴ
def sizeSq (Y : Fam r n) := ∑ i, energy (Y i)

lemma small_purity {u n c : ℝ} (hc : 0 < c) (hmax : c ≤ 1/4096)
    (hn : 0 ≤ n) (nc : n*c ≤ 1) (hu : 0 ≤ u)
    (b : u^2 ≤ n*c*(3*u+Real.sqrt ((u^2+4*u)*(n+u)))) : c*u ≤ 1/56 := by
  by_contra! h
  have u0 : 73 < u := by
    nlinarith only [h, mul_le_mul_of_nonneg_right hmax hu]
  have big : n ≤ 56*u := by
    apply le_of_mul_le_mul_right _ hc
    nlinarith only [h,nc]
  have lhs : u^2 - 3*u ≤ Real.sqrt ((u^2+4*u)*(n+u)) := by
    have q := mul_le_mul_of_nonneg_right nc
      (show 0 ≤ 3*u + Real.sqrt ((u^2+4*u)*(n+u)) by positivity)
    linarith
  have p : 0 ≤ u^2 - 3*u := by nlinarith
  have q := pow_le_pow_left₀ p lhs 2
  rw [Real.sq_sqrt (by positivity)] at q
  have z : (u^2+4*u)*(n+u) ≤ (u^2+4*u)*(57*u) := by
    gcongr
    linarith
  have su : 0 < u^2 := by positivity
  have q' : u^2 - 63*u - 219 ≤ 0 := by
    apply le_of_mul_le_mul_right _ su
    nlinarith only [q,z]
  nlinarith

lemma small_factor {u c w : ℝ} (hc : 0 < c) (hmax : c ≤ 1/4096)
    (hw : 0 ≤ w) (hu : 0 ≤ u) (b : c*u ≤ 1/56) :
    c*(Real.sqrt (u*w^2) + w) + Real.sqrt (u*(2*c*w^2)) ≤ w/5 := by
  have t : c*Real.sqrt (u*w^2) ≤ w/400 := by
    have v : c^2*u ≤ 1/(4096*56) := by
      nlinarith only [mul_le_mul b hmax hc.le (by norm_num)]
    have d : (c*Real.sqrt (u*w^2))^2 ≤ (w/400)^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right v (sq_nonneg w),sq_nonneg w]
    exact le_of_sq_le_sq d (by positivity)
  have e : Real.sqrt (u*(2*c*w^2)) ≤ 19*w/100 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith only [mul_le_mul_of_nonneg_right b (sq_nonneg w),sq_nonneg w]
  linarith [mul_le_mul_of_nonneg_right hmax hw]


lemma proj_fix (yo : ortho Y) (i : Fin n) : proj Y (Y i) = Y i := by
  unfold ortho at yo
  simp [proj,yo,ite_smul]

lemma proj_dist (yo : ortho Y) (T : Mat r) :
    energy (T - proj Y T) = energy T - ∑ i, Complex.normSq ((Y i)ᴴ * T).trace := by
  unfold ortho at yo
  have coeff (i : Fin n) : ((Y i)ᴴ * proj Y T).trace = ((Y i)ᴴ * T).trace := by
    simp [proj,Matrix.mul_sum,trace_sum,trace_smul,yo]
  have lin (X : Mat r) : ((proj Y T)ᴴ * X).trace =
      ∑ i, conj ((Y i)ᴴ * T).trace * ((Y i)ᴴ * X).trace := by
    simp only [proj,conjTranspose_sum,conjTranspose_smul,Matrix.sum_mul,
      Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul,Complex.star_def]
  have first : ((proj Y T)ᴴ * T).trace =
      ((∑ i, Complex.normSq ((Y i)ᴴ * T).trace : ℝ) : ℂ) := by
    simp only [lin,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]
  have both : ((proj Y T)ᴴ * proj Y T).trace =
      ((∑ i, Complex.normSq ((Y i)ᴴ * T).trace : ℝ) : ℂ) := by
    simp only [lin,coeff,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]
  have rev := Matrix.trace_conjTranspose ((proj Y T)ᴴ * T)
  rw [conjTranspose_mul,conjTranspose_conjTranspose,first,Complex.star_def,
    Complex.conj_ofReal] at rev
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub,ec,ec,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_sub,trace_sub,trace_sub,trace_sub,rev,first,both]
  ring

lemma resid_eq {Z : Fam r p} (yo : ortho Y) (zo : ortho Z) :
    sizeSq (resid Y Z) = (n:ℝ) - p + sizeSq (resid Z Y) := by
  have unitE {l : ℕ} (W : Fam r l) (wo : ortho W) (i : Fin l) : energy (W i) = 1 := by
    unfold ortho at wo
    simp [energy,wo]
  have cross :
      (∑ i, ∑ j, Complex.normSq ((Z j)ᴴ * Y i).trace) =
        ∑ j, ∑ i, Complex.normSq ((Y i)ᴴ * Z j).trace := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_conj,← Complex.star_def,← trace_conjTranspose,
      conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [sizeSq,resid,proj_dist zo,proj_dist yo,unitE Y yo,unitE Z zo,
    Finset.sum_sub_distrib,cross,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

lemma contract_sub (Y : Fam r n) (Z : Fam r p) (T : Mat r) :
    FlatCov.applyY Y T - FlatCov.applyY Z T =
      contract Y (resid Y Z) T - contract (resid Z Y) Z T := by
  have rev (i : Fin n) (j : Fin p) :
      star ((Z j)ᴴ * Y i).trace = ((Y i)ᴴ * Z j).trace := by
    rw [← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]
  have middle : (∑ i, Y i * T * (proj Z (Y i))ᴴ) =
      ∑ j, proj Y (Z j) * T * (Z j)ᴴ := by
    simp only [proj,conjTranspose_sum,conjTranspose_smul,rev,Matrix.mul_sum,
      Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
    rw [Finset.sum_comm]
  simp only [FlatCov.applyY,contract,resid,conjTranspose_sub,Matrix.mul_sub,
    Matrix.sub_mul,Finset.sum_sub_distrib,middle]
  abel

lemma ortho_star (yo : ortho Y) : ortho (fun i => (Y i)ᴴ) := by
  intro i j
  change (((Y i)ᴴ)ᴴ * (Y j)ᴴ).trace = _
  rw [conjTranspose_conjTranspose,trace_mul_comm,yo j i]
  simp only [eq_comm (a:=j) (b:=i)]

lemma part_adjoint (ha : ∀ i, (A i).IsHermitian)
    (yp : ∀ i, part A (Y i) = Y i) (i : Fin n) : part A (Y i)ᴴ = (Y i)ᴴ := by
  rw [← FlatAction.part_star ha,yp i]

lemma trace_bessel (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (yp : ∀ i, part A (Y i) = Y i) (yo : ortho Y) (L : Mat r) :
    (∑ i, Complex.normSq (Y i * L).trace) ≤ ∑ j, Complex.normSq (A j * L).trace := by
  have p := FlatCov.small ha hg yp yo L
  have eq : energy (part A L) = ∑ j, Complex.normSq (A j * L).trace := by
    apply Complex.ofReal_injective
    rw [ec,← FlatAction.project ha hg,FlatThird.test_part ha,Complex.ofReal_sum]
  exact p.trans_eq eq

lemma bessel (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (yp : ∀ i, part A (Y i) = Y i) (yo : ortho Y) (Z U : Fam r p) :
    (∑ i, energy (contract Z U (Y i))) ≤ ∑ j, energy (contract Z U (A j)) := by
  let L (p q : Fin r) := ∑ t, (U t)ᴴ * Matrix.single q p (1:ℂ) * Z t
  have entry (X : Mat r) (p q : Fin r) :
      contract Z U X p q = (X * L p q).trace := by
    simp only [contract,L,Matrix.sum_apply,Matrix.mul_sum,trace_sum]
    refine sum_congr rfl fun t _ => ?_
    let E : Mat r := Matrix.single q p 1
    have turn : (X * ((U t)ᴴ * E * Z t)).trace = (E * (Z t * X * (U t)ᴴ)).trace := by
      rw [trace_mul_comm X,Matrix.mul_assoc (U t)ᴴ E (Z t),
          Matrix.mul_assoc (U t)ᴴ (E * Z t) X,trace_mul_comm (U t)ᴴ]
      simp only [Matrix.mul_assoc]
    unfold E at turn
    rw [turn,trace_single_mul,one_smul]
  have en (T : Mat r) : energy T = ∑ q, ∑ p, Complex.normSq (T p q) := by
    apply Complex.ofReal_injective
    rw [FlatAction.ec]
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Complex.star_def,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]
  simp only [en,entry]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_le_sum fun q _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact sum_le_sum fun p _ => trace_bessel ha hg yp yo (L p q)



lemma proj_mul_energy (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i*A j).trace = if i=j then 1 else 0)
    (hc : 0<c) (X Y : Mat r) :
    energy (part A (Xᴴ*Y)) ≤ 2*c*energy X*energy Y := by
  let W := part A (Xᴴ*Y)
  have wp : part A W = W := FlatAction.part_proj hg _
  have up := FlatCeil.observable_max h ha hc wp
  have bound : energy (X*W) ≤ (2*c*energy W)*energy X := by
    rw [energy, conjTranspose_mul, Matrix.mul_assoc Wᴴ Xᴴ,
      trace_mul_comm Wᴴ, ← Matrix.mul_assoc Xᴴ X, Matrix.mul_assoc (Xᴴ*X)]
    exact FlatFloor.prod_bound (Matrix.posSemidef_conjTranspose_mul_self X) up
  have pair : (Yᴴ * (X*W)).trace = (energy W : ℂ) := by
    rw [ec]
    have p := FlatAction.project ha hg (Xᴴ*Y)
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] at p
    exact p
  have cs : Complex.normSq (Yᴴ * (X*W)).trace ≤ energy Y * energy (X*W) := by
    simpa using FlatAction.cs (fun _ : Fin 1 => Y) (fun _ : Fin 1 => X*W)
  rw [pair, Complex.normSq_ofReal] at cs
  change energy W ≤ _
  rcases (ep W).eq_or_lt with hz | hp
  · rw [← hz]
    exact mul_nonneg (mul_nonneg (by positivity) (ep X)) (ep Y)
  · apply le_of_mul_le_mul_left _ hp
    calc
      energy W * energy W ≤ energy Y * energy (X*W) := by simpa only [sq] using cs
      _ ≤ energy Y * ((2*c*energy W)*energy X) := mul_le_mul_of_nonneg_left bound (ep Y)
      _ = energy W * (2*c*energy X*energy Y) := by ring

lemma mul_energy (X Y : Mat r) : energy (Xᴴ*Y) ≤ energy X*energy Y := by
  have expand (Z : Mat r) : energy Z = ∑ i, ∑ j, ‖Z j i‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [ec]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      Complex.star_def, Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_conj_mul_self]
  rw [mul_comm (energy X), expand, expand Y, expand X, Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [Matrix.mul_apply]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [conjTranspose_apply, norm_mul, norm_star]
  rw [mul_comm (∑ k, ‖Y k i‖ ^ 2)]
  exact Finset.sum_mul_sq_le_sq_mul_sq univ (fun k => ‖X k j‖) (fun k => ‖Y k i‖)

def purityVal (Y : Fam r n) : ℝ := ∑ i, ∑ j, energy ((Y i)ᴴ * Y j)

lemma purityVal_bound (h : flat A c) (ha : ∀ i,(A i).IsHermitian)
    (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (hc : 0 < c) {d : ℝ} (hd : c ≤ d) (hmax : d ≤ 1/4096) (nc : n*d ≤ 1)
    (yp : ∀ i, part A (Y i) = Y i) (yo : ortho Y) :
    d * purityVal Y ≤ 1/56 := by
  have lt := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n)
  have hh := FlatCeil.purity_ineq h ha ht hg hc Y yp yo (lt.trans nc)
  let E := ∑ i, Y i * (Y i)ᴴ
  have eq : purityVal Y = (E*E).trace.re := by
    have f := FlatCov.dsq (fun i => (Y i)ᴴ) (show (1:Mat r).IsHermitian from Matrix.isHermitian_one)
    simp only [mass,conjTranspose_conjTranspose,Matrix.mul_one] at f
    unfold purityVal
    rw [Finset.sum_comm]
    exact f
  have up : 0 ≤ purityVal Y := sum_nonneg fun i _ => sum_nonneg fun j _ => ep _
  rw [eq] at up ⊢
  apply small_purity (hc.trans_le hd) hmax (Nat.cast_nonneg n) nc up
  exact le_trans hh (mul_le_mul_of_nonneg_right lt (by positivity))

lemma size_nn (U : Fam r n) : 0 ≤ sizeSq U := sum_nonneg fun _ _ => ep _

lemma unproj (Y U : Fam r n) :
    (∑ i, ∑ j, (((Y i)ᴴ * Y j)ᴴ * ((U i)ᴴ * U j)).trace.re)
      ≤ Real.sqrt (purityVal Y * sizeSq U ^ 2) := by
  have g : ∑ p : Fin n × Fin n, energy (-((U p.1)ᴴ * U p.2)) ≤ sizeSq U ^ 2 := by
    rw [Fintype.sum_prod_type, sq, sizeSq, Finset.sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    have ne (T : Mat r) : energy (-T) = energy T := by simp [energy]
    rw [ne]
    exact mul_energy _ _
  have a := FlatCov.family_bound (fun p : Fin n × Fin n => (Y p.1)ᴴ * Y p.2)
    _ (show (∑ p : Fin n × Fin n, energy ((Y p.1)ᴴ * Y p.2)) ≤ purityVal Y from
      by rw [Fintype.sum_prod_type]; exact le_rfl) g
  simp only [Fintype.sum_prod_type,Matrix.mul_neg,trace_neg,Complex.neg_re,sum_neg_distrib] at a
  exact neg_le_neg_iff.mp a

lemma costs (h : flat A c) (ha : ∀ i,(A i).IsHermitian)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (hc : 0 < c) (Y U : Fam r n) :
    -Real.sqrt (purityVal Y * (2*c*sizeSq U ^ 2)) ≤
      ∑ i, ∑ j, (((Y i)ᴴ * Y j)ᴴ * part A ((U i)ᴴ * U j)).trace.re := by
  have g : ∑ p : Fin n × Fin n, energy (part A ((U p.1)ᴴ * U p.2)) ≤ 2*c*sizeSq U ^ 2 := by
    rw [Fintype.sum_prod_type, sq, sizeSq,Finset.sum_mul,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc,Finset.mul_sum]
    exact sum_le_sum fun j _ => proj_mul_energy h ha hg hc _ _
  have a := FlatCov.family_bound (fun p : Fin n × Fin n => (Y p.1)ᴴ * Y p.2)
    _ (show (∑ p : Fin n × Fin n, energy ((Y p.1)ᴴ * Y p.2)) ≤ purityVal Y from
      by rw [Fintype.sum_prod_type]; exact le_rfl) g
  rw [Fintype.sum_prod_type] at a
  exact a

lemma full (h : flat A c) (ha : ∀ i,(A i).IsHermitian)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (hc : 0 < c) (hmax : c ≤ 1/4096) (yo : ortho Y)
    (py : c * purityVal Y ≤ 1/56) (U : Fam r n) :
    ∑ i, energy (contract Y U (A i)) ≤ sizeSq U / 5 := by
  have turn (i : Fin m) (j l : Fin n) :
      (((Y j * A i * (U j)ᴴ)ᴴ) * (Y l * A i * (U l)ᴴ)).trace =
        (A i * ((Y j)ᴴ * Y l) * A i * ((U l)ᴴ * U j)).trace := by
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,(ha i).eq, Matrix.mul_assoc]
    rw [trace_mul_comm (U j)]
    simp only [Matrix.mul_assoc]
  have expand (i : Fin m) : energy (contract Y U (A i)) =
      ∑ l, ∑ j, (A i * ((Y j)ᴴ * Y l) * A i * ((U l)ᴴ * U j)).trace.re := by
    simp only [energy,contract,conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum,trace_sum,
      Complex.re_sum,turn]
  have piece (j l : Fin n) :
      (avg A ((Y j)ᴴ * Y l) * ((U l)ᴴ * U j)).trace.re =
        c * ((((Y l)ᴴ * Y j)ᴴ * ((U l)ᴴ * U j)).trace.re +
            (if j=l then energy (U l) else 0)) -
          (((Y l)ᴴ * Y j)ᴴ * part A ((U l)ᴴ * U j)).trace.re := by
    rw [eq_sub_of_add_eq (QUniform.channel h _),Matrix.sub_mul,trace_sub,
      FlatAction.self, Matrix.smul_mul,Matrix.add_mul,Matrix.smul_mul,
      Matrix.one_mul,trace_smul,trace_add,trace_smul,yo j l,conjTranspose_mul,
      conjTranspose_conjTranspose]
    by_cases d : j=l
    · subst j
      simp [energy]
    · simp [d]
  have combine (l : Fin n) :
      (∑ i, ∑ j, (A i * ((Y j)ᴴ * Y l) * A i * ((U l)ᴴ * U j)).trace.re) =
        ∑ j, (avg A ((Y j)ᴴ * Y l) * ((U l)ᴴ * U j)).trace.re := by
    simp only [avg, Matrix.sum_mul,trace_sum,Complex.re_sum]
    rw [Finset.sum_comm]
  simp_rw [expand]
  rw [Finset.sum_comm]
  simp_rw [combine, piece]
  simp only [sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  have b := small_factor hc hmax (size_nn U)
    (show 0 ≤ purityVal Y from sum_nonneg fun i _ => sum_nonneg fun j _ => ep _) py
  have p := mul_le_mul_of_nonneg_left (unproj Y U) hc.le
  have q := costs h ha hg hc Y U
  unfold sizeSq at b p q
  unfold sizeSq
  linarith only [b,p,q]

def reading (Y : Fam r n) (T : Mat r) : Mat r := proj Y T + applyY Y T

lemma scale (X V : Mat r) :
    9 * energy X ≤ 90 * energy (X+V) + 10 * energy V := by
  have e : 90 * energy (X+V) + 10*energy V - 9*energy X =
      energy ((9:ℂ) • X + (10:ℂ) • V) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,
      ec,conjTranspose_add,conjTranspose_smul,Matrix.add_mul,Matrix.mul_add,
      Matrix.smul_mul,Matrix.mul_smul,trace_add,trace_smul,smul_eq_mul,star_ofNat]
    ring
  apply sub_nonneg.mp
  rw [e]
  exact ep _

lemma compare {Z : Fam r p} (pn : p ≤ n) (h : flat A c) (ha : ∀ i,(A i).IsHermitian)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (hc : 0 < c) (hmax : c ≤ 1/4096)
    (yp : ∀ i, part A (Y i) = Y i) (yo : ortho Y) (zo : ortho Z)
    (py : c * purityVal Y ≤ 1/56) (pz : c * purityVal Z ≤ 1/56) :
    sizeSq (resid Y Z) ≤ 90 * ∑ i, energy (reading Y (Y i) - reading Z (Y i)) := by
  let U := resid Y Z
  let V := resid Z Y
  have eq : sizeSq V ≤ sizeSq U := by
    change sizeSq (resid Z Y) ≤ sizeSq (resid Y Z)
    rw [resid_eq yo zo]
    linarith only [show (p:ℝ) ≤ n by exact_mod_cast pn]
  have low := (bessel ha hg yp yo Y U).trans (full h ha hg hc hmax yo py U)
  have up := (bessel ha hg (part_adjoint ha yp) (ortho_star yo) Z V).trans
    (full h ha hg hc hmax zo pz V)
  have swap (T : Mat r) : energy (contract V Z T) = energy (contract Z V Tᴴ) := by
    rw [← es (contract V Z T)]
    simp only [contract,conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  let Q := fun i => applyY Y (Y i) - applyY Z (Y i)
  have diff (i : Fin n) :
      energy (Q i) ≤ 2*(energy (contract Y U (Y i)) + energy (contract Z V (Y i)ᴴ)) := by
    rw [← swap,← para]
    have f : Q i = contract Y U (Y i) - contract V Z (Y i) := contract_sub _ _ _
    rw [f]
    exact le_add_of_nonneg_right (ep _)
  have loss : (∑ i, energy (Q i)) ≤ 4*sizeSq U / 5 := by
    have a := Finset.sum_le_sum (s:=univ) (fun i _ => diff i)
    rw [← mul_sum,sum_add_distrib] at a
    linarith only [eq,up,low,a]
  have pt (i : Fin n) : 9*energy (U i) ≤
      90*energy (reading Y (Y i) - reading Z (Y i)) + 10*energy (Q i) := by
    have f : reading Y (Y i) - reading Z (Y i) = U i + Q i := by
      simp only [U,Q,reading,resid,proj_fix yo]
      abel
    rw [f]
    exact scale _ _
  have sum := sum_le_sum (s:=univ) (fun i _ => pt i)
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at sum
  change sizeSq U ≤ _
  unfold sizeSq at loss ⊢
  linarith only [sum,loss]
end
end FlatRec

theorem flat_observable_residual_stability {r m n l p : ℕ}
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (B : Fin l → Matrix (Fin r) (Fin r) ℂ)
    (Y : Fin n → Matrix (Fin r) (Fin r) ℂ) (Z : Fin p → Matrix (Fin r) (Fin r) ℂ)
    (c d : ℝ) (pn : p ≤ n) (hd : 0 < d) (dc : d ≤ c)
    (hmax : c ≤ 1/4096) (hn : (n:ℝ)*c ≤ 1)
    (ha : ∀ i,(A i).IsHermitian) (hb : ∀ i,(B i).IsHermitian)
    (ta : ∀ i,(A i).trace=0) (tb : ∀ i,(B i).trace=0)
    (ga : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (gb : ∀ i j,(B i*B j).trace=if i=j then 1 else 0)
    (fa : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose*A i*x) () ())^2 =
      (c:ℂ)*((x.conjTranspose*x) () ())^2)
    (fb : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose*B i*x) () ())^2 =
      (d:ℂ)*((x.conjTranspose*x) () ())^2)
    (yp : ∀ i,QUniform.part A (Y i)=Y i)
    (zp : ∀ i,QUniform.part B (Z i)=Z i)
    (yo : ∀ i j,((Y i)ᴴ * Y j).trace=if i=j then 1 else 0)
    (zo : ∀ i j,((Z i)ᴴ * Z j).trace=if i=j then 1 else 0) :
    (n:ℝ)-p ≤ (∑ i, FlatAction.energy (Y i - FlatRec.proj Z (Y i))) ∧
    (∑ i, FlatAction.energy (Y i - FlatRec.proj Z (Y i))) ≤
      90 * ∑ i, FlatAction.energy (FlatRec.reading Y (Y i) - FlatRec.reading Z (Y i)) := by
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using fa x
  have g : QUniform.flat B d := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using fb x
  have hc : 0 < c := hd.trans_le dc
  have pc : (p:ℝ)*c ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast pn : (p:ℝ) ≤ n) hc.le) hn
  constructor
  · change (n:ℝ)-p ≤ FlatRec.sizeSq (FlatRec.resid Y Z)
    rw [FlatRec.resid_eq yo zo]
    exact le_add_of_nonneg_right (FlatRec.size_nn _)
  · exact FlatRec.compare pn h ha ga hc hmax yp yo zo
      (FlatRec.purityVal_bound h ha ta ga hc le_rfl hmax hn yp yo)
      (FlatRec.purityVal_bound g hb tb gb hd dc hmax pc zp zo)
