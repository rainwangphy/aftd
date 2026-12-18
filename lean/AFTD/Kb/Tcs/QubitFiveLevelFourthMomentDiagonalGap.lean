import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLossStrictNearDiagonal
import AFTD.Kb.Tcs.Wt

/-!
# qubit_five_level_fourth_moment_diagonal_gap

Topic: quantum   Node: 7e1132e0f7fe

Provenance: original. Related work: OP-3544 and arXiv:2612.14414, equation (3). Refutes a proposed auxiliary fourth-moment estimate for the maximal diagonal energy, not part of the paper. Experiments 67067, 67068, 67069.

There are four traceless trace-orthonormal Hermitian complex five by five matrices A with summed squared diagonal mass at most 11/4 after every simultaneous unitary change of basis, yet 4/5 plus the sum of the real parts of tr(A_i A_j A_i A_j) over all ordered pairs is greater than 11/4.
-/

namespace QCycle5
open Complex Matrix Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

def step (x y : ℂ) := conj x * y

lemma overlap (x y z : ℂ) :
    2 * (step x y * conj (step y z)).re ≤ normSq y ^ 2 / 3 + 3 * normSq x * normSq z := by
  have h := normSq_nonneg (y^2 - 3 * x * z)
  simp only [step, normSq_apply, pow_two, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im] at *
  norm_num at h
  linarith only [h]

lemma separate (x y z w : ℂ) :
    2 * (step x y * conj (step z w)).re ≤ normSq x * normSq w + normSq y * normSq z := by
  have h := normSq_nonneg (x * w - y * z)
  simp only [step, normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im] at *
  linarith only [h]

lemma cycle_expand (a b c d e : ℂ) :
    normSq (a+b+c+d+e) =
     normSq a + normSq b + normSq c + normSq d + normSq e +
     2*((a*conj b).re + (b*conj c).re + (c*conj d).re + (d*conj e).re + (e*conj a).re +
        (a*conj c).re + (b*conj d).re + (c*conj e).re + (d*conj a).re + (e*conj b).re) := by
  simp only [normSq_apply, add_re, add_im, mul_re, conj_re, conj_im]
  ring

def control (a b c d e : ℝ) :=
  (a^2+b^2+c^2+d^2+e^2)/3 + 2*(a*b+b*c+c*d+d*e+e*a) + 4*(a*c+b*d+c*e+d*a+e*b)

lemma step_sq (a b : ℂ) : normSq (step a b) = normSq a * normSq b := by
  simp [step]

lemma cycle_est (a b c d e : ℂ) :
    normSq (step a b + step b c + step c d + step d e + step e a) ≤
      control (normSq a) (normSq b) (normSq c) (normSq d) (normSq e) := by
  rw [cycle_expand]
  simp only [step_sq, control]
  linarith only [overlap a b c, overlap b c d, overlap c d e, overlap d e a, overlap e a b,
    separate a b c d, separate b c d e, separate c d e a, separate d e a b, separate e a b c]

def fstD (a b c d e : ℝ) := 10*a+3*b-8*c-8*d+3*e
def sndD (_a b c d e : ℝ) := 8*b+5*c-5*d-8*e

lemma control_bound {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    (fstD a b c d e)^2/246 + (sndD a b c d e)^2/178 + 2/5 * control a b c d e ≤
    11/20 * (a+b+c+d+e)^2 := by
  unfold fstD sndD control
  linarith only [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e,
    mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg ha hd, mul_nonneg ha he,
    mul_nonneg hb hc, mul_nonneg hb hd, mul_nonneg hb he,
    mul_nonneg hc hd, mul_nonneg hc he, mul_nonneg hd he]
end
end QCycle5

namespace QCycle5
open Complex Matrix Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

abbrev K := Fin 4
abbrev J := Fin 5
abbrev Mat := Matrix J J ℂ
def raw : K → Mat := ![
  !![10,0,0,0,0; 0,3,0,0,0; 0,0,-8,0,0; 0,0,0,-8,0; 0,0,0,0,3],
  !![0,0,0,0,0; 0,8,0,0,0; 0,0,5,0,0; 0,0,0,-5,0; 0,0,0,0,-8],
  !![0,1,0,0,1; 1,0,1,0,0; 0,1,0,1,0; 0,0,1,0,1; 1,0,0,1,0],
  !![0,1,0,0,-1; -1,0,1,0,0; 0,-1,0,1,0; 0,0,-1,0,1; 1,0,0,-1,0]]
def wt : K → ℝ := ![1/246,1/178,1/10,1/10]
def ph (i : K) : ℂ := if i.val = 3 then I else 1
def coef (i : K) : ℂ := (Real.sqrt (wt i) : ℂ) * ph i
def A (i : K) : Mat := coef i • raw i
def inv (i : K) : ℝ := if i.val = 3 then -wt i else wt i
def tab : Matrix K K ℂ :=
  !![18354,4352,152,-152;4352,9442,110,-110;152,110,30,-10;-152,-110,-10,30]

lemma scale (i : K) : coef i ^ 2 = (inv i : ℂ) ∧ normSq (coef i) = wt i := by
  have p : 0 ≤ wt i := by fin_cases i <;> norm_num [wt]
  simp only [coef, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt p, map_mul,
    Complex.normSq_ofReal, ← pow_two, ph, inv]
  split_ifs <;> simp [Complex.I_sq, Real.sq_sqrt p] <;> ring

lemma herm (i : K) : (A i).IsHermitian := by
  change (A i)ᴴ = A i
  rw [A, Matrix.conjTranspose_smul]
  have h : (raw i)ᴴ = ((if i.val = 3 then -1 else 1 : ℂ) • raw i) := by
    ext j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [raw,K]
  rw [h,smul_smul]
  congr 1
  unfold coef ph
  split_ifs <;> simp [Complex.conj_I]

lemma hollow_trace (i : K) : (A i).trace = 0 := by
  rw [A,Matrix.trace_smul]
  have h : (raw i).trace = 0 := by
    fin_cases i <;> norm_num [raw, Matrix.trace, Fin.sum_univ_succ]
  rw [h,smul_zero]

lemma raw_gram (i j : K) :
    (raw i * raw j).trace = if i=j then (inv i : ℂ)⁻¹ else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [raw,inv,wt,Fin.ext_iff,Matrix.trace,Matrix.mul_apply, Fin.sum_univ_succ]

lemma gram (i j : K) : (A i * A j).trace = if i=j then 1 else 0 := by
  rw [A,A, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,raw_gram]
  split_ifs with h
  · subst j
    rw [smul_eq_mul,smul_eq_mul,← mul_assoc,← pow_two,(scale i).1]
    exact mul_inv_cancel₀ (by fin_cases i <;> norm_num [inv,wt])
  · simp

lemma raw_four (i j : K) :
    ((raw i * raw j)*(raw i * raw j)).trace = tab i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [raw,tab,Matrix.trace,Matrix.mul_apply, Fin.sum_univ_succ]

lemma four (i j : K) :
    (A i * A j * A i * A j).trace = (inv i : ℂ) * (inv j : ℂ) * tab i j := by
  rw [Matrix.mul_assoc (A i * A j)]
  simp only [A, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,raw_four]
  rw [← (scale i).1,← (scale j).1]
  ring

lemma moment : 11/4 < 4/5 + ∑ i, ∑ j, (A i * A j * A i * A j).trace.re := by
  simp only [four]
  norm_num [Fin.sum_univ_succ,inv,wt,tab]
end
end QCycle5

namespace QCycle5
open Complex Matrix Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

def val (x : J → ℂ) (M : Mat) := ∑ k, (∑ j, conj (x j) * M j k) * x k
def packet (x : J → ℂ) := step (x 0) (x 1) + step (x 1) (x 2) + step (x 2) (x 3) +
  step (x 3) (x 4) + step (x 4) (x 0)

lemma eval_zero (x : J → ℂ) :
    val x (raw 0) = ↑(fstD (normSq (x 0)) (normSq (x 1)) (normSq (x 2))
      (normSq (x 3)) (normSq (x 4))) := by
  norm_num [raw, val, Fin.sum_univ_succ, fstD, Complex.normSq_eq_conj_mul_self]
  rw [show x ((2:Fin 3).succ.succ) = x 4 from rfl,show x ((2:Fin 4).succ) = x 3 from rfl]
  ring

lemma eval_one (x : J → ℂ) :
    val x (raw 1) = ↑(sndD (normSq (x 0)) (normSq (x 1)) (normSq (x 2))
      (normSq (x 3)) (normSq (x 4))) := by
  norm_num [raw, val, Fin.sum_univ_succ, sndD, Complex.normSq_eq_conj_mul_self]
  rw [show x ((2:Fin 3).succ.succ) = x 4 from rfl,show x ((2:Fin 4).succ) = x 3 from rfl]
  ring

lemma eval_two (x : J → ℂ) : val x (raw 2) = packet x + conj (packet x) := by
  rw [show raw 2 = !![0,1,0,0,1; 1,0,1,0,0; 0,1,0,1,0; 0,0,1,0,1; 1,0,0,1,0] from rfl]
  norm_num [raw,val,Fin.sum_univ_succ,packet,step]
  rw [show x ((2:Fin 3).succ.succ) = x 4 from rfl,show x ((2:Fin 4).succ) = x 3 from rfl]
  ring

lemma eval_three (x : J → ℂ) : val x (raw 3) = packet x - conj (packet x) := by
  rw [show raw 3 = !![0,1,0,0,-1; -1,0,1,0,0; 0,-1,0,1,0; 0,0,-1,0,1; 1,0,0,-1,0] from rfl]
  norm_num [raw,val,Fin.sum_univ_succ,packet,step]
  rw [show x ((2:Fin 3).succ.succ) = x 4 from rfl,show x ((2:Fin 4).succ) = x 3 from rfl]
  ring

lemma equiv (x : J → ℂ) (i : K) : normSq (val x (A i)) = wt i * normSq (val x (raw i)) := by
  have hv : val x (A i) = coef i * val x (raw i) := by
    simp only [val, A, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun k _ => mul_left_comm _ _ _
  rw [hv, map_mul,(scale i).2]

lemma norm_pair (z : ℂ) :
    normSq (z+conj z) + normSq (z-conj z) = 4 * normSq z := by
  simp only [normSq_apply,add_re,add_im,sub_re,sub_im,conj_re,conj_im]
  ring

lemma col_bound (x : J → ℂ) (hx : ∑ k, normSq (x k) = 1) :
    ∑ i, normSq (val x (A i)) ≤ 11/20 := by
  have h := cycle_est (x 0) (x 1) (x 2) (x 3) (x 4)
  have d := control_bound (normSq_nonneg (x 0)) (normSq_nonneg (x 1)) (normSq_nonneg (x 2))
    (normSq_nonneg (x 3)) (normSq_nonneg (x 4))
  have hx' : normSq (x 0)+normSq (x 1)+normSq (x 2)+normSq (x 3)+normSq (x 4) = 1 := by
    simpa [Fin.sum_univ_succ,add_assoc] using hx
  rw [hx'] at d
  change normSq (packet x) ≤ _ at h
  simp only [equiv]
  rw [Fin.sum_univ_four,eval_zero,eval_one,eval_two,eval_three]
  rw [show wt 2 = 1/10 from rfl, show wt 3 = 1/10 from rfl]
  norm_num [wt, Complex.normSq_ofReal]
  linarith only [d,h,norm_pair (packet x)]

lemma diag_bound (U : Mat) (hu : Uᴴ * U = 1) :
    QFlat.diagMass (n:=5) (QFlat.changeBasis A U) ≤ 11/4 := by
  unfold QFlat.diagMass
  rw [sum_comm]
  calc
    _ ≤ ∑ _k : J, (11:ℝ)/20 := by
      refine sum_le_sum fun k _ => ?_
      let x := fun j => U j k
      have hu' : (∑ j, conj (x j) * x j) = 1 := by
        simpa [x, Matrix.mul_apply] using congrArg (fun M : Mat => M k k) hu
      have hx : ∑ j, normSq (x j) = 1 := by
        apply Complex.ofReal_injective
        simpa [Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self] using hu'
      have hv : ∀ i, QFlat.changeBasis (n:=5) A U i k k = val x (A i) := by
        intro i
        simp [val,x,QFlat.changeBasis,Matrix.mul_apply]
      simp only [hv]
      exact col_bound x hx
    _ = _ := by norm_num [J]
end
end QCycle5

theorem qubit_five_level_fourth_moment_diagonal_gap : ∃ A : Fin 4 → Matrix (Fin 5) (Fin 5) ℂ,
    (∀ i, (A i).IsHermitian) ∧ (∀ i, (A i).trace = 0) ∧
    (∀ i j, (A i * A j).trace = if i=j then 1 else 0) ∧
    (∀ U : Matrix (Fin 5) (Fin 5) ℂ, U.conjTranspose*U=1 →
      QFlat.diagMass (n:=5) (QFlat.changeBasis A U) ≤ 11/4) ∧
    11/4 < 4/5 + ∑ i, ∑ j, (A i * A j * A i * A j).trace.re := by exact ⟨QCycle5.A,QCycle5.herm,QCycle5.hollow_trace,QCycle5.gram,QCycle5.diag_bound,QCycle5.moment⟩
