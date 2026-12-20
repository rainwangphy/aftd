import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableCubicEqualitySquare
import AFTD.Kb.Tcs.FlatObservableTripleEnergy
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.F

/-!
# flat_observable_spectral_rounding

Topic: quantum   Node: 0741cff7cb42

Provenance: original. Related work: OP-4066, motivated by arXiv:2610.36076 Theorem 2. Quantitative extension of flat_observable_cubic_equality_square using the block matrix of projected products. Experiments 70075, 70128, 70131 and 70141.

Let A be m traceless Hermitian complex r by r matrices with trace(A i times A j) equal to the Kronecker delta. Suppose c is a positive real number and for every complex column x of length r the sum over i of (xᴴ A i x)² equals c times (xᴴ x)². For any natural r and m with m ≥ 1 and any real u with 0 ≤ u ≤ 1 let s = 1/√c and E = rc²+3c−1. If s⁴·(c·(r+1))·E ≤ (1−u²)² then there exists a natural number n such that |r + s·(m−(c−1)·r) + m·r − 2·n| ≤ (u+2)/(2·(u+1)²) · (s⁴·m·E) + s³·E·(m+|c−1|·r)/2.
-/

open scoped Matrix ComplexConjugate
open Matrix Finset
namespace FlatRound
open QUniform FlatIntegral
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

def K (u : ℝ) := (u+2) / (2*(u+1)^2)
lemma Kpos {u : ℝ} (hu : 0 ≤ u) : 0 ≤ K u := by unfold K; positivity

lemma sign_error {u y : ℝ} (hu : 0 ≤ u) (hy : u ≤ |y|) :
    |y + y*(1-y^2)/2 + 1 - (if 0 ≤ y then (2:ℝ) else 0)| ≤ K u * (1-y^2)^2 := by
  have top (z : ℝ) (hz : u ≤ z) :
      |z + z*(1-z^2)/2 - 1| ≤ K u * (1-z^2)^2 := by
    have hz0 := hu.trans hz
    rw [show z + z*(1-z^2)/2 - 1 = -((z+2)*(1-z)^2/2) by ring,abs_neg,abs_of_nonneg (by positivity)]
    unfold K
    field_simp
    nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hz)
      (show 0 ≤ u*z + 2*u + 2*z + 3 by positivity)) (sq_nonneg (1-z))]
  split_ifs with h
  · rw [abs_of_nonneg h] at hy
    convert top y hy using 2 <;> ring
  · rw [abs_of_neg (not_le.mp h)] at hy
    rw [← abs_neg]
    convert top (-y) hy using 2 <;> ring

open scoped ComplexOrder
lemma rounding {ι : Type} [Fintype ι] (f : ι → ℝ) (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (v b : ℝ) (hv : (∑ i, (1 - f i ^ 2)^2) ≤ v) (he : ∀ i, (1-f i^2)^2 ≤ (1-u^2)^2)
    (hb : |∑ i, f i*(1-f i^2)| ≤ b) :
    ∃ n : ℕ, |(∑ i, f i) + Fintype.card ι - 2*(n:ℝ)| ≤ K u * v + b/2 := by
  classical
  have hy (i : ι) : u ≤ |f i| := by
    have h' := he i
    have hh : 1-f i^2 ≤ 1-u^2 := by nlinarith [show 0 ≤ 1-u^2 by nlinarith]
    nlinarith [sq_abs (f i),abs_nonneg (f i)]
  let s := univ.filter (fun i => 0 ≤ f i)
  refine ⟨s.card,?_⟩
  let w (i : ι) := f i + f i*(1-f i^2)/2 + 1 - (if 0 ≤ f i then (2:ℝ) else 0)
  have h₁ : |∑ i, w i| ≤ K u * v := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (s:=univ) (fun i _ => sign_error hu (hy i))).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hv (Kpos hu)
  have ee : (∑ i, w i) = (∑ i, f i) + (∑ i, f i*(1-f i^2))/2 +
      Fintype.card ι - 2*(s.card:ℝ) := by
    unfold w s
    rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← sum_div,← sum_filter,
      sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ]
    ring
  rw [ee,abs_le] at h₁
  rw [abs_le] at hb ⊢
  constructor <;> linarith only [h₁,hb]

lemma spectral {ι : Type} [Fintype ι] [DecidableEq ι]
    (J : Matrix ι ι ℂ) (hj : J.IsHermitian)
    (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) (v b : ℝ)
    (hv : ((1 - J*J)*(1 - J*J)).trace.re ≤ v) 
    (w : ℝ) (hw : ((w:ℂ) • (1:Matrix ι ι ℂ)-(1-J*J)*(1-J*J)).PosSemidef)
    (he : w ≤ (1-u^2)^2)
    (hb : |(J*(1-J*J)).trace.re| ≤ b) :
    ∃ n : ℕ, |J.trace.re + Fintype.card ι - 2*(n:ℝ)| ≤ K u * v + b/2 := by
  let U : Matrix ι ι ℂ := hj.eigenvectorUnitary
  let f := hj.eigenvalues
  let F := diagonal (fun i => (f i:ℂ))
  have hu' : Uᴴ*U = 1 := by
    simpa [U,Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hj.eigenvectorUnitary
  have uh := mul_eq_one_comm.mp hu'
  let L (M : Matrix ι ι ℂ) := Uᴴ * M * U
  have lmul (M N) : L (M*N) = L M * L N := by
    simp only [L,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ,uh,Matrix.one_mul]
  have ltr (M) : M.trace = (L M).trace := by
    unfold L
    rw [Matrix.trace_mul_cycle,uh,Matrix.one_mul]
  have lJ : L J = F := by
    have ev : J = U * F * Uᴴ := by
      simpa [U,F,f,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_def]
        using hj.spectral_theorem
    unfold L
    rw [ev,Matrix.mul_assoc Uᴴ,Matrix.mul_assoc (U * _) Uᴴ U,hu',Matrix.mul_one,
      ← Matrix.mul_assoc,hu',Matrix.one_mul]
  have lD : L (1-J*J) = diagonal (fun i => ((1-f i^2:ℝ):ℂ)) := by
    have h : L (1-J*J) = 1 - L (J*J) := by
      simp only [L,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hu']
    rw [h,lmul,lJ]
    unfold F
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i=j <;> simp [hij,Matrix.one_apply,diagonal_apply,sq]
  rw [ltr,lmul,lD,diagonal_mul_diagonal,trace_diagonal] at hv
  rw [ltr,lmul,lJ,lD] at hb
  unfold F at hb
  rw [diagonal_mul_diagonal,trace_diagonal] at hb
  rw [ltr J,lJ]
  unfold F
  rw [trace_diagonal]
  simp only [← Complex.ofReal_mul,Complex.re_sum,Complex.ofReal_re,← Complex.ofReal_pow,← sq] at hv hb ⊢
  refine rounding f u hu hu1 v b hv ?_ hb
  intro i
  have eq : L ((w:ℂ) • (1:Matrix ι ι ℂ)-(1-J*J)*(1-J*J)) =
      (w:ℂ) • (1:Matrix ι ι ℂ) - L ((1-J*J)*(1-J*J)) := by
    simp only [L,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hu']
  have h := hw.conjTranspose_mul_mul_same U
  change (L _).PosSemidef at h
  rw [eq,lmul,lD,diagonal_mul_diagonal] at h
  have e := Complex.nonneg_iff.mp (h.diag_nonneg (i:=i)) |>.1
  rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,
      diagonal_apply_eq,← Complex.ofReal_mul,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re] at e
  exact le_trans (by rw [sq]; exact sub_nonneg.mp e) he
end
end FlatRound
open scoped Matrix ComplexConjugate
open Matrix Finset
namespace FlatRound
open QUniform FlatIntegral
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

def T (A : Fam r m) := block (fun i j => part A (A i * A j))
lemma herm (ha : ∀ i, (A i).IsHermitian) :
    (R A).IsHermitian ∧ (X A).IsHermitian := by
  constructor
  · change (R A)ᴴ = R A
    ext ⟨i,p⟩ ⟨j,q⟩
    change ((A j * A i)ᴴ) p q = (A i * A j) p q
    rw [conjTranspose_mul,(ha j).eq,(ha i).eq]
  · change (X A)ᴴ = X A
    ext ⟨i,p⟩ ⟨j,q⟩
    change ((A i * A j)ᴴ) p q = (A j * A i) p q
    rw [conjTranspose_mul,(ha i).eq,(ha j).eq]
lemma rel (ha : flat A c) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    :
    R A * R A = ((c:ℂ)*(r+1)) • R A ∧
    X A * X A + T A = (c:ℂ) • (1+R A) ∧
    X A * R A = ((c:ℂ)-1) • R A ∧
    R A * X A = ((c:ℂ)-1) • R A := by
  refine ⟨?_,?_,?_,?_⟩
  · ext ⟨i,p⟩ ⟨j,q⟩
    have e : ∑ k, A i * A k * (A k * A j) = ((c:ℂ)*(r+1)) • (A i * A j) := by
      simp only [Matrix.mul_assoc,← Matrix.mul_sum]
      simp_rw [← Matrix.mul_assoc (A _) (A _) (A j)]
      rw [← Matrix.sum_mul,size ha ht,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul]
    rw [R,block_mul,e]; rfl
  · ext ⟨i,p⟩ ⟨j,q⟩
    have e : (∑ k, A k * A i * (A j * A k)) + part A (A i * A j) =
        (c:ℂ) • (A i * A j + (A i * A j).trace • (1 : Mat r)) := by
      have t := channel ha (A i * A j)
      simpa only [QUniform.avg,Matrix.mul_assoc] using t
    rw [Matrix.add_apply,X,block_mul]
    change (∑ k, A k * A i * (A j * A k)) p q + part A (A i * A j) p q = _
    rw [← Matrix.add_apply,e]
    simp only [R,block,Matrix.smul_apply,Matrix.add_apply,Matrix.one_apply,Matrix.of_apply,
      hg,smul_eq_mul,Prod.mk.injEq]
    split_ifs <;> simp_all only [one_mul,zero_mul,zero_add,add_zero,add_comm,not_true_eq_false,
      and_self,false_and,and_false]
  · ext ⟨i,p⟩ ⟨j,q⟩
    have e : ∑ k, A k * A i * (A k * A j) = ((c:ℂ)-1) • (A i * A j) := by
      simp_rw [← Matrix.mul_assoc _ (A _) (A j)]
      rw [← Matrix.sum_mul,← avg,diff ha ht hg,Matrix.smul_mul]
    rw [X,R,block_mul,e]; rfl
  · ext ⟨i,p⟩ ⟨j,q⟩
    have e : ∑ k, A i * A k * (A j * A k) = ((c:ℂ)-1) • (A i * A j) := by
      simp_rw [Matrix.mul_assoc (A i),← Matrix.mul_assoc (A _) (A j) (A _)]
      rw [← Matrix.mul_sum,← avg,diff ha ht hg,Matrix.mul_smul]
    rw [R,X,block_mul,e]; rfl

lemma ptr (ha : ∀ i, (A i).IsHermitian) (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (B : QUniform.Mat r) :
    (part A Bᴴ * part A B).trace = ∑ k, (Complex.normSq (A k * B).trace : ℂ) := by
  have t (k : Fin m) : (A k * part A B).trace = (A k * B).trace := by
    simp [part,Matrix.mul_sum,Matrix.mul_smul,trace_smul,trace_sum,hg,mul_ite]
  rw [part,Matrix.sum_mul,trace_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul,trace_smul,t,smul_eq_mul,Complex.normSq_eq_conj_mul_self]
  rw [← Complex.star_def,← Matrix.trace_conjTranspose,conjTranspose_mul,(ha k).eq,
    trace_mul_comm Bᴴ]

lemma trprod (B C : Fin m → Fin m → QUniform.Mat r) :
    (block B * block C).trace = ∑ i, ∑ j, (B i j * C j i).trace := by
  simp only [trace,diag_apply,Fintype.sum_prod_type,block_mul,Matrix.sum_apply]
  exact sum_congr rfl fun i _ => sum_comm

lemma trT (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0) (ht : ∀ i, (A i).trace=0) :
    (T A * T A).trace = ((m*(r*c^2 + 3*c - 1) : ℝ) : ℂ) ∧
    |(X A * T A).trace.re| ≤ m*(r*c^2 + 3*c - 1) := by
  have norm : (∑ i, ∑ j, ∑ k, Complex.normSq (A k * (A i * A j)).trace) =
      m*(r*c^2 + 3*c - 1) := by
    simp_rw [FlatThird.energy h ha ht hg]
    simp <;> ring
  rw [← norm,T,X,trprod,trprod,sum_comm (f:=fun i j =>
    (part A (A i * A j) * part A (A j * A i)).trace)]
  constructor
  · push_cast
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simpa only [conjTranspose_mul,(ha i).eq,(ha j).eq] using ptr ha hg (A i * A j)
  · rw [sum_comm (f:=fun i j => (A j * A i * part A (A j * A i)).trace)]
    simp only [part,Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul,
      Complex.re_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    rw [Matrix.trace_mul_comm (A i * A j)]
    generalize (A k * (A i * A j)).trace = z
    rw [Complex.mul_re,Complex.normSq_apply,abs_le]
    constructor <;> nlinarith [sq_nonneg z.re,sq_nonneg z.im]
end
end FlatRound
open scoped Matrix ComplexConjugate
open Matrix Finset
namespace FlatRound
open QUniform FlatIntegral
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Sq (ι : Type) := Matrix ι ι ℂ
def adjust (P X : Sq ι) (s b : ℝ) := (s:ℂ) • X + ((1-s*b : ℝ):ℂ) • P

lemma algebra (P X T : Sq ι) (s b c e d : ℝ) (hs : s^2*c=1)
    (he : e = c*(1+d)-b^2)
    (pp : P*P=P) (xp : X*P=(b:ℂ) • P) (px : P*X=(b:ℂ) • P)
    (xx : X*X+T=(c:ℂ) • (1+(d:ℂ) • P)) :
    let J := adjust P X s b
    1-J*J = ((s^2:ℝ):ℂ) • (T-(e:ℂ) • P) ∧
    (1-J*J)*(1-J*J) = ((s^4:ℝ):ℂ) • (T*T-((e^2:ℝ):ℂ) • P) ∧
    J*(1-J*J) = ((s^3:ℝ):ℂ) • (X*T-((e*b:ℝ):ℂ) • P) := by
  have hsc : (s:ℂ)^2*c=1 := by exact_mod_cast hs
  have hT : T = (c:ℂ) • (1+(d:ℂ) • P) - X*X := by rw [← xx,add_sub_cancel_left]
  have tp : T*P = (e:ℂ) • P := by
    rw [hT,Matrix.sub_mul,Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,
        pp,Matrix.mul_assoc,xp,Matrix.mul_smul,xp,he]
    push_cast
    module
  have pt : P*T = (e:ℂ) • P := by
    rw [hT,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,
        pp,← Matrix.mul_assoc,px,Matrix.smul_mul,px,he]
    push_cast
    module
  dsimp only
  have f : 1-adjust P X s b * adjust P X s b = ((s^2:ℝ):ℂ) • (T-(e:ℂ) • P) := by
    rw [adjust,hT,he,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
    simp only [Matrix.smul_mul,Matrix.mul_smul,pp,xp,px]
    push_cast
    have h1 (Y : Sq ι) : ((s:ℂ)^2*c) • Y = Y := by rw [hsc,one_smul]
    linear_combination (norm:=module) -h1 (1:Sq ι) + h1 P
  refine ⟨f,?_,?_⟩
  · rw [f,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub]
    simp only [Matrix.smul_mul,Matrix.mul_smul,pp,tp,pt]
    push_cast
    module
  · rw [f,adjust,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_sub,
        Matrix.mul_sub,pt,Matrix.mul_smul,Matrix.mul_smul,xp,pp]
    push_cast
    module

lemma numeric (P X T : Sq ι) (s b c e d : ℝ) (hs : s^2*c=1) (sp : 0 ≤ s) (ep : 0 ≤ e)
    (he : e = c*(1+d)-b^2)
    (pp : P*P=P) (xp : X*P=(b:ℂ) • P) (px : P*X=(b:ℂ) • P)
    (xx : X*X+T=(c:ℂ) • (1+(d:ℂ) • P)) (rp : P.trace = (r:ℂ)) (xm : X.trace=(m:ℂ))
    (tt : (T*T).trace = ((m*e:ℝ):ℂ)) (xt : |(X*T).trace.re| ≤ m*e) :
    let J := adjust P X s b
    J.trace.re = r + s*(m-b*r) ∧
    ((1-J*J)*(1-J*J)).trace.re ≤ s^4 * m * e ∧
    |(J*(1-J*J)).trace.re| ≤ s^3 * e * (m+|b| *r) := by
  obtain ⟨_,h₂,h₃⟩ := algebra P X T s b c e d hs he pp xp px xx
  dsimp only at h₂ h₃ ⊢
  refine ⟨?_,?_,?_⟩
  · rw [adjust,trace_add,trace_smul,trace_smul,rp,xm,smul_eq_mul,smul_eq_mul]
    simp [Complex.mul_re]
    ring
  · rw [h₂,trace_smul,trace_sub,trace_smul,tt,rp,smul_eq_mul,smul_eq_mul]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.sub_re,Complex.natCast_re]
    nlinarith only [show 0 ≤ s^4*e^2*r by positivity]
  · rw [h₃,trace_smul,trace_sub,trace_smul,rp,smul_eq_mul,smul_eq_mul]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.sub_re,Complex.natCast_re,abs_mul,abs_of_nonneg (pow_nonneg sp 3)]
    have a : |(X*T).trace.re - e*b*r| ≤ m*e + |e*b*(r:ℝ)| :=
      (abs_sub _ _).trans (add_le_add xt le_rfl)
    rw [abs_mul,abs_mul,abs_of_nonneg ep,abs_of_nonneg (show 0 ≤ (r:ℝ) by positivity)] at a
    linarith only [mul_le_mul_of_nonneg_left a (pow_nonneg sp 3)]
end
end FlatRound
open scoped Matrix ComplexConjugate
open Matrix Finset
namespace FlatRound
open QUniform FlatIntegral
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

abbrev WorkSq (ι : Type) := Matrix ι ι ℂ
open scoped Kronecker ComplexOrder
def coeff (A : Fam r m) (k : Fin m) : QUniform.Mat m :=
  Matrix.of (fun i j => (A k * (A i * A j)).trace)

lemma coeff_herm (ha : ∀ i, (A i).IsHermitian) (k : Fin m) :
    (coeff A k).IsHermitian := by
  change (coeff A k)ᴴ = _
  ext i j
  rw [conjTranspose_apply,coeff,of_apply,of_apply,← Matrix.trace_conjTranspose,
      conjTranspose_mul,conjTranspose_mul,(ha k).eq,(ha i).eq,(ha j).eq,trace_mul_comm]

lemma coeff_sq (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    {e : ℝ} (ert : R A * T A = (e:ℂ) • R A) :
    ∑ k, coeff A k * coeff A k = (e:ℂ) • (1:QUniform.Mat m) := by
  ext i j
  have f : (∑ h, A i * A h * part A (A h * A j)) = (e:ℂ) • (A i * A j) := by
    ext p q
    have eq := congrFun (congrFun ert (i,p)) (j,q)
    rw [R,T,block_mul] at eq
    exact eq
  have tr := congrArg Matrix.trace f
  rw [trace_smul,hg,smul_eq_mul] at tr
  simp only [part,Matrix.mul_sum,trace_sum,Matrix.mul_smul,trace_smul,smul_eq_mul] at tr
  rw [sum_comm] at tr
  simp only [coeff,Matrix.sum_apply,Matrix.mul_apply,of_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply]
  refine Eq.trans ?_ tr
  refine sum_congr rfl fun k _ => sum_congr rfl fun h _ => ?_
  rw [Matrix.trace_mul_comm (A i * A h),mul_comm]

variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma factor (L N : Fin m → WorkSq ι) (Y : WorkSq ι) (d e : ℝ) (dp : 0<d)
    (ll : (∑ k, (L k)ᴴ * L k) = (d:ℂ) • (1:WorkSq ι))
    (nn : (∑ k, (N k)ᴴ * N k) = (e:ℂ) • (1:WorkSq ι))
    (ln : (∑ k, (L k)ᴴ * N k) = Y) (nl : (∑ k, (N k)ᴴ * L k) = Y)
    (hy : Yᴴ=Y) :
    (((d*e:ℝ):ℂ) • (1:WorkSq ι) - Y*Y).PosSemidef := by
  let W := fun k => (d:ℂ) • N k - L k * Y
  have f : ∑ k, (W k)ᴴ * W k =
      (d:ℂ) • (((d*e:ℝ):ℂ) • (1:WorkSq ι) - Y*Y) := by
    have h (k : Fin m) : (W k)ᴴ * W k =
        (d:ℂ) • (d:ℂ) • ((N k)ᴴ * N k) -
        (d:ℂ) • ((N k)ᴴ * L k) * Y -
        (d:ℂ) • (Y * ((L k)ᴴ * N k)) +
        Y * ((L k)ᴴ * L k) * Y := by
      simp only [W,conjTranspose_sub,conjTranspose_mul,conjTranspose_smul,
        Complex.star_def,Complex.conj_ofReal,hy,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,
        Matrix.mul_smul,Matrix.mul_assoc]
      simp only [smul_sub]
      abel
    simp_rw [h]
    rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← Finset.smul_sum,← Finset.smul_sum,
        nn,← Matrix.sum_mul,← Finset.smul_sum,nl,← Finset.smul_sum,← Matrix.mul_sum,ln,
        ← Matrix.sum_mul,← Matrix.mul_sum,ll,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
    push_cast
    module
  have p : (∑ k, (W k)ᴴ * W k).PosSemidef :=
    posSemidef_sum _ (fun k _ => posSemidef_conjTranspose_mul_self (W k))
  have dp' : (0:ℂ) < d := by exact_mod_cast dp
  rw [f] at p
  have t := p.smul (inv_nonneg.mpr dp'.le)
  rwa [inv_smul_smul₀ dp'.ne'] at t

lemma upper (ha : ∀ i, (A i).IsHermitian) (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    {d e : ℝ} (dp : 0 < d) (ert : R A * T A = (e:ℂ) • R A)
    (aa : ∑ i, A i * A i = (d:ℂ) • (1:QUniform.Mat r)) :
    (((d*e:ℝ):ℂ) • (1:Big r m) - T A*T A).PosSemidef := by
  let L : Fin m → Big r m := fun k => (1:QUniform.Mat m) ⊗ₖ A k
  let N : Fin m → Big r m := fun k => coeff A k ⊗ₖ (1:QUniform.Mat r)
  have f : ∑ k, coeff A k ⊗ₖ A k = T A := by
    ext ⟨i,p⟩ ⟨j,q⟩
    simp only [coeff,T,block,part,of_apply,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,kronecker_apply]
  have l (i : Fin m) : (L i)ᴴ = L i := by
    unfold L
    rw [conjTranspose_kronecker,conjTranspose_one,(ha i).eq]
  have n (i : Fin m) : (N i)ᴴ = N i := by
    unfold N
    rw [conjTranspose_kronecker,conjTranspose_one,(coeff_herm ha i).eq]
  apply factor L N _ _ _ dp
  · simp only [l,L,← mul_kronecker_mul,Matrix.one_mul]
    rw [← show (1:QUniform.Mat m) ⊗ₖ (∑ k, A k * A k) =
        ∑ k, (1:QUniform.Mat m) ⊗ₖ (A k * A k) by
          ext ⟨i,p⟩ ⟨j,q⟩; simp only [Matrix.sum_apply,kronecker_apply,Finset.mul_sum],
        aa,kronecker_smul,one_kronecker_one]
  · simp only [n,N,← mul_kronecker_mul,Matrix.one_mul]
    rw [← show (∑ k, coeff A k * coeff A k) ⊗ₖ (1:QUniform.Mat r) =
        ∑ k, (coeff A k * coeff A k) ⊗ₖ (1:QUniform.Mat r) by
          ext ⟨i,p⟩ ⟨j,q⟩; simp only [Matrix.sum_apply,kronecker_apply,Finset.sum_mul],
        coeff_sq hg ert,smul_kronecker,one_kronecker_one]
  · simpa only [l,L,N,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one] using f
  · simpa only [n,L,N,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one] using f
  · rw [← f,conjTranspose_sum]
    exact sum_congr rfl fun i _ => by rw [conjTranspose_kronecker,(coeff_herm ha i).eq,(ha i).eq]
end
end FlatRound
open scoped Matrix ComplexConjugate
open Matrix Finset
namespace FlatRound
open QUniform FlatIntegral
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma rt (A : Fam r m) (c b d e : ℝ) (he : e=c*(1+d)-b^2)
    (rr : R A*R A=(d:ℂ) • R A) (rx : R A*X A=(b:ℂ) • R A)
    (xx : X A*X A+T A=(c:ℂ) • (1+R A)) :
    R A*T A=(e:ℂ) • R A := by
  have hT : T A = (c:ℂ) • (1+R A)-X A*X A := by rw [← xx,add_sub_cancel_left]
  rw [hT,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_one,rr,← Matrix.mul_assoc,
    rx,Matrix.smul_mul,rx,he]
  push_cast
  module
lemma sq_upper (P T D : Sq ι) (s d e : ℝ) (pp : P*P=P) (ph : Pᴴ=P)
    (td : (((d*e:ℝ):ℂ) • (1:Sq ι) - T*T).PosSemidef)
    (dd : D*D = ((s^4:ℝ):ℂ) • (T*T-((e^2:ℝ):ℂ) • P)) :
    (((s^4*d*e:ℝ):ℂ) • (1:Sq ι) - D*D).PosSemidef := by
  have hp : P.PosSemidef := by
    simpa only [ph,pp] using posSemidef_conjTranspose_mul_self P
  have h : (0:ℂ) ≤ ((e^2:ℝ):ℂ) := by exact_mod_cast sq_nonneg e
  have h' : (0:ℂ) ≤ ((s^4:ℝ):ℂ) := by exact_mod_cast (show 0 ≤ s^4 by positivity)
  have f := (td.add (hp.smul h)).smul h'
  rw [dd,show ((s^4*d*e:ℝ):ℂ) = ((s^4:ℝ):ℂ)*((d*e:ℝ):ℂ) by push_cast; ring,
      mul_smul,← smul_sub,sub_sub_eq_add_sub,add_sub_right_comm]
  exact f
end
end FlatRound
open QUniform FlatIntegral FlatRound Matrix
open scoped Matrix
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

theorem flat_observable_spectral_rounding {r m : ℕ} (hm : 1 ≤ m)
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (p : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    let s := (Real.sqrt c)⁻¹
    let E := (r:ℝ)*c^2 + 3*c - 1
    s^4*(c*(r+1))*E ≤ (1-u^2)^2 →
    ∃ n : ℕ, |(r:ℝ) + s*(m-(c-1)*r) + m*r - 2*n| ≤
      (u+2)/(2*(u+1)^2) * (s^4*m*E) + s^3*E*(m+|c-1| *r)/2 := by
  intro s E hv
  have h : flat A c := by
    intro x
    simpa only [QUniform.f,Matrix.mul_one] using hf x
  let d := c*((r:ℝ)+1)
  let b := c-1
  have hd : (d:ℂ) ≠ 0 := by unfold d; exact_mod_cast (show c*((r:ℝ)+1) ≠ 0 by positivity)
  have hs : s^2 * c = 1 := by
    unfold s
    rw [inv_pow,Real.sq_sqrt p.le,inv_mul_cancel₀ p.ne']
  have sp : 0 ≤ s := by unfold s; positivity
  have ep : 0 ≤ E := by
    unfold E
    rw [← FlatThird.energy h ha ht hg ⟨0,hm⟩]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  obtain ⟨rr,xx,xr,rx⟩ := FlatRound.rel h ht hg
  have dc : (d:ℂ) = (c:ℂ)*(r+1) := by simp [d]
  have bc : (b:ℂ) = (c:ℂ)-1 := by simp [b]
  rw [← dc] at rr
  rw [← bc] at xr rx
  let P := (d:ℂ)⁻¹ • R A
  have dp : (d:ℂ) • P = R A := smul_inv_smul₀ hd _
  have pp : P*P=P := by
    unfold P
    rw [Matrix.smul_mul,Matrix.mul_smul,rr,inv_smul_smul₀ hd]
  have xp : X A*P=(b:ℂ) • P := by unfold P; rw [Matrix.mul_smul,xr,smul_comm]
  have px : P*X A=(b:ℂ) • P := by unfold P; rw [Matrix.smul_mul,rx,smul_comm]
  have rp : P.trace = (r:ℂ) := by
    have mr : (m:ℂ) = (d:ℂ)*r := by
      unfold d
      exact_mod_cast scale h ht hg
    apply mul_left_cancel₀ hd
    rw [← smul_eq_mul,← trace_smul,dp,← mr,R,block_tr]
    simp [hg]
  have xm : (X A).trace = (m:ℂ) := by simp [X,block_tr,hg]
  have xx' : X A * X A + T A = (c:ℂ) • (1+(d:ℂ) • P) := by rw [dp]; exact xx
  obtain ⟨tt,xt⟩ := trT h ha hg ht
  have ee : E = c*(1+d)-b^2 := by unfold E d b; ring
  obtain ⟨h₁,h₂,h₃⟩ := numeric P (X A) (T A) s b c E d hs sp ep ee pp xp px xx' rp xm tt xt
  have ja : (adjust P (X A) s b).IsHermitian := by
    obtain ⟨hr,hx⟩ := FlatRound.herm ha
    change (adjust P (X A) s b)ᴴ = _
    simp [adjust,P,hr.eq,hx.eq]
  have ph : Pᴴ=P := by simp [P,(FlatRound.herm ha).1.eq]
  have dp' : 0 < d := by unfold d; positivity
  have aa : ∑ i, A i * A i = (d:ℂ) • (1:QUniform.Mat r) := by rw [dc]; exact size h ht
  have td := upper ha hg dp' (rt A c b d E ee rr rx xx) aa
  have dd := (algebra P (X A) (T A) s b c E d hs ee pp xp px xx').2.1
  have f := sq_upper P (T A) _ s d E pp ph td dd
  obtain ⟨n,hn⟩ := FlatRound.spectral _ ja u hu hu1 _ _ h₂ _ f hv h₃
  refine ⟨n,?_⟩
  rw [h₁,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul] at hn
  exact hn
