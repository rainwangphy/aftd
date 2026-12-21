import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.GameTheoryEconomics.Strict
import AFTD.Kb.Tcs.G

/-!
# flat_observable_unitary_symmetry_trace

Topic: quantum   Node: c4dbccb159bb

Provenance: original. Related work: OP-4066. Compare arXiv:2610.36076, Theorem 2 and Section 3.3. That paper treats subsets of the Pauli basis and a discrete update rule, and explicitly leaves continuous symmetries for future work. Here the observables can be arbitrary trace-orthonormal traceless Hermitian matrices. Numerical checks 70779 and 70792.

Let r and m be natural numbers. Let A be m traceless Hermitian complex r by r matrices with trace(A i times A j) equal to the Kronecker delta. Suppose that for some positive real c, for every complex column x of length r the sum over i of (xᴴ A i x)² equals c times (xᴴ x)². Assume r is positive. Let U be a complex r by r matrix satisfying Uᴴ U = I, different from a times the identity for every complex a. If U times A i times Uᴴ belongs to the complex linear span of the A j for every i, then (1−c) times the squared modulus of trace(U) is at most (cr+1)(r+2).
-/

open scoped Matrix ComplexConjugate
open Matrix Finset
namespace FlatAction
open QUniform
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

lemma cs0 (P Q : Mat r) (a b : ℂ) :
    energy (a • P - b • Q) = Complex.normSq a * energy P + Complex.normSq b * energy Q -
      2*(conj a*b*(Pᴴ*Q).trace).re := by
  have f (Z W : Mat r) : energy (Z-W) =
      energy Z + energy W - 2*(Zᴴ*W).trace.re := by
    have hh : (Wᴴ*Z).trace.re = (Zᴴ*W).trace.re := by
      rw [← Complex.conj_re (Wᴴ*Z).trace,← Complex.star_def,
        ← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [energy,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,trace_sub,
      Complex.sub_re,hh]
    ring
  rw [f,esc,esc,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    trace_smul,trace_smul,Complex.star_def]
  simp only [smul_eq_mul,mul_assoc]

lemma cs (P Q : Fam r m) :
    Complex.normSq (∑ i, ((P i)ᴴ*Q i).trace) ≤
      (∑ i, energy (P i))*(∑ i, energy (Q i)) := by
  let a := ∑ i, ((P i)ᴴ*Q i).trace
  let b := ∑ i, energy (P i)
  have bp : 0 ≤ b := sum_nonneg (fun i _ => ep _)
  rcases bp.eq_or_lt with e|e
  · have z := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun i => energy (P i))
        (fun _ _ => ep _)).mp e.symm
    have zp (i : Fin m) : P i = 0 := by
      by_contra hn
      exact (en hn).ne' (z i (mem_univ i))
    simp [zp,energy]
  have good : 0 ≤ ∑ i, energy (a • P i - (b:ℂ) • Q i) := sum_nonneg (fun i _ => ep _)
  simp_rw [cs0] at good
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← Complex.re_sum,
    ← mul_sum,Complex.normSq_ofReal] at good
  have h1 : (conj a*(b:ℂ)*a).re = b*Complex.normSq a := by
    rw [mul_comm (conj a),mul_assoc,← Complex.normSq_eq_conj_mul_self]
    simp
  rw [h1] at good
  apply le_of_mul_le_mul_left _ e
  change _ * Complex.normSq a ≤ b * (b * _)
  change 0 ≤ Complex.normSq a*b+b*b*(∑ i, energy (Q i)) - 2*(b*Complex.normSq a) at good
  linarith only [good]

lemma eu (U : Mat r) (hu : Uᴴ * U = 1) : energy U = r := by
  simp [energy,hu]

lemma strict (hr : 0 < r) (U : Mat r) (hu : Uᴴ * U=1)
    (hne : ∀ a : ℂ, U ≠ a • (1:Mat r)) :
    Complex.normSq U.trace < (r:ℝ)^2 := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have hne' : (r:ℂ) • U - U.trace • (1:Mat r) ≠ 0 := by
    intro e
    apply hne ((r:ℂ)⁻¹ * U.trace)
    have rn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [mul_smul,← sub_eq_zero.mp e,inv_smul_smul₀ rn]
  have h := en hne'
  rw [cs0,eu U hu,eu 1 (by simp),Matrix.mul_one,trace_conjTranspose,
    Complex.star_def,Complex.conj_natCast,mul_assoc,mul_comm U.trace,← Complex.normSq_eq_conj_mul_self] at h
  simp at h
  apply lt_of_mul_lt_mul_left _ hp.le
  nlinarith only [h]
lemma innsum (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0) (U : Mat r) (hu : Uᴴ*U=1) :
    ∑ i, ((A i)ᴴ*(U*A i*Uᴴ)).trace.re =
      c*r+c*Complex.normSq U.trace-energy (part A U) := by
  have hi (i : Fin m) : ((A i)ᴴ*(U*A i*Uᴴ)).trace =
      (Uᴴ * (A i*U*A i)).trace := by
    rw [(ha i).eq,← Matrix.mul_assoc,trace_mul_comm _ Uᴴ]
    simp only [Matrix.mul_assoc]
  simp_rw [hi]
  rw [← Complex.re_sum,← trace_sum,← Matrix.mul_sum,← avg,eq_sub_of_add_eq (channel h U),
    Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,hu,
    trace_sub,trace_smul,trace_add,trace_one,Fintype.card_fin,trace_smul,trace_conjTranspose,
    project ha hg,← ec,Complex.star_def,smul_eq_mul,smul_eq_mul,mul_comm U.trace,
    ← Complex.normSq_eq_conj_mul_self]
  simp
  <;> ring
lemma eunit (U Z : Mat r) (hu : Uᴴ * U = 1) : energy (U * Z * Uᴴ) = energy Z := by
  rw [energy,energy,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
    Matrix.mul_assoc U,trace_mul_comm U]
  simp only [Matrix.mul_assoc,hu,Matrix.mul_one]
  rw [← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul]

lemma frame (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0) (U : Mat r) (hu : Uᴴ * U = 1) :
    ∑ i, energy (A i + U*A i*Uᴴ) =
      2*(c*r*(r+2)+c*Complex.normSq U.trace-energy (part A U)) := by
  have ea (i : Fin m) : energy (A i) = 1 := by
    simp [energy,(ha i).eq,hg]
  have ei (X Y : Mat r) : (Yᴴ*X).trace.re = (Xᴴ*Y).trace.re := by
    rw [← Complex.conj_re (Yᴴ*X).trace,← Complex.star_def,← trace_conjTranspose,
      conjTranspose_mul,conjTranspose_conjTranspose]
  simp_rw [diag_cross (A _),eunit U _ hu,ea,ei (A _),sum_add_distrib]
  rw [innsum h ha hg U hu]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,scale h ht hg]
  ring

lemma bil (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (U : Mat r) (hu : Uᴴ * U = 1)
    (hb : ∀ i, U*A i*Uᴴ ∈ Submodule.span ℂ (Set.range A)) :
    ∑ i, ((A i + U*A i*Uᴴ)ᴴ * part A (U*A i)).trace = 2*(c:ℂ)*(r+1)*U.trace := by
  have e (i : Fin m) : ((A i + U*A i*Uᴴ)ᴴ * part A (U*A i)).trace =
      2*(U*(A i*A i)).trace := by
    have fa : part A (A i) = A i := by simp [part,hg,ite_smul]
    rw [mix ha hg,part_add,fa,fix hg (hb i),conjTranspose_add,conjTranspose_mul,
      conjTranspose_conjTranspose,conjTranspose_mul,(ha i).eq,Matrix.add_mul,
      trace_add,part_coeff hg]
    have hf : part A (U*(A i*Uᴴ)) = U*(A i*Uᴴ) := by
      rw [← Matrix.mul_assoc,fix hg (hb i)]
    rw [← self (A := A),hf,← Matrix.mul_assoc (U*(A i*Uᴴ)) U,
      Matrix.mul_assoc U (A i*Uᴴ),Matrix.mul_assoc (A i) Uᴴ,hu,Matrix.mul_one]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm (A i),Matrix.mul_assoc]
    ring
  simp_rw [e]
  rw [← mul_sum,← trace_sum,← Matrix.mul_sum,size h ht,Matrix.mul_smul,Matrix.mul_one,trace_smul]
  simp only [smul_eq_mul]
  ring
lemma numeric {n a b : ℝ} (hn : 0 < n) (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a < n^2)
    (u : 0 ≤ 2*(c*n*(n+2)+c*a-b))
    (v : 0 ≤ c*(c*n+1)*n+(2*c-1)*b+c*(1-c)*a)
    (e : (2*c*(n+1))^2*a ≤
      2*(c*n*(n+2)+c*a-b)*(c*(c*n+1)*n+(2*c-1)*b+c*(1-c)*a)) :
    (1-c)*a ≤ (c*n+1)*(n+2) := by
  by_cases h : 1 ≤ 2*c
  · calc
      _ ≤ c*a := by nlinarith
      _ ≤ c*n^2 := mul_le_mul_of_nonneg_left ha'.le hc.le
      _ ≤ _ := by nlinarith
  have i : 2*(c*n*(n+2)+c*a-b) ≤ 2*(c*n*(n+2)+c*a) := by linarith
  have j : c*(c*n+1)*n+(2*c-1)*b+c*(1-c)*a ≤ c*(c*n+1)*n+c*(1-c)*a := by
    linarith [mul_nonpos_of_nonpos_of_nonneg (show 2*c-1 ≤ 0 by linarith) hb]
  have z := e.trans (mul_le_mul i j v (u.trans i))
  apply le_of_mul_le_mul_left _ (show 0 < 2*c^2*(n^2-a) by
    exact mul_pos (by positivity) (sub_pos.mpr ha'))
  linear_combination z

lemma trace_bound (hr : 0 < r) (hc : 0 < c) (h : flat A c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (U : Mat r) (hu : Uᴴ * U = 1)
    (hne : ∀ a : ℂ, U ≠ a • (1:Mat r))
    (hb : ∀ i, U*A i*Uᴴ ∈ Submodule.span ℂ (Set.range A)) :
    (1-c)*Complex.normSq U.trace ≤ (c*r+1)*(r+2) := by
  have hh := cs (fun i => A i + U*A i*Uᴴ) (fun i => part A (U * A i))
  rw [bil h ha ht hg U hu hb,frame h ha ht hg U hu,genR h ha ht hg,eu U hu,
    Complex.normSq_mul,
    show 2*(c:ℂ)*(r+1) = ((2*c*(r+1):ℝ):ℂ) by push_cast; rfl,
    Complex.normSq_ofReal,← sq] at hh
  apply numeric (by exact_mod_cast hr : (0:ℝ)<r) hc (Complex.normSq_nonneg _)
    (ep (part A U)) (strict hr U hu hne) _ _ hh
  · rw [← frame h ha ht hg U hu]
    exact sum_nonneg fun i _ => ep _
  · have g := genR h ha ht hg U
    rw [eu U hu] at g
    rw [← g]
    exact sum_nonneg fun i _ => ep _
end
end FlatAction

theorem flat_observable_unitary_symmetry_trace {r m : ℕ} (hr : 0 < r)
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (hc : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (U : Matrix (Fin r) (Fin r) ℂ) (hu : U.conjTranspose * U = 1)
    (hne : ∀ a : ℂ, U ≠ a • (1 : Matrix (Fin r) (Fin r) ℂ))
    (hb : ∀ i, U * A i * U.conjTranspose ∈ Submodule.span ℂ (Set.range A)) :
    (1-c)*Complex.normSq U.trace ≤ (c*r+1)*(r+2) := by
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using hf x
  exact FlatAction.trace_bound hr hc h ha ht hg U hu hne hb
