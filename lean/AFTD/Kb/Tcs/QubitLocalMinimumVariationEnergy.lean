import AFTD.Prelude
import AFTD.Kb.Tcs.QubitTracelessFrameHilbertSchmidtBessel
import AFTD.Kb.Tcs.G

/-!
# qubit_local_minimum_variation_energy

Topic: quantum   Node: e6a35a523f17

Provenance: helper lemma. OP-3544, IN-2261. Theorem 1 and equations (3) and (7) of arXiv:2612.14414 give a zero-loss guarantee for at most n−2 Hermitian matrices and use local variations of the loss. The paper does not give the worst loss at a local minimum in the critical dimension. Companion estimates for the critical local minima result. Experiment 67078.

For trace-orthonormal Hermitian A and Hermitian two by two D indexed by n−1 labels, set W(Y)=∑ A_i Y D_i. On any finite real Frobenius orthonormal list of n by two complex matrices Y the sum of squared Frobenius norms of W(Y) is at most twice the sum of squared Frobenius norms of the D_i.
-/

namespace QSpur
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

def work (A : Family n) (D : Fin (n-1) → Two) (Y : Plane n) : Plane n :=
  ∑ i, A i * Y * D i

lemma adj (A : Family n) (D : Fin (n-1) → Two)
    (hA : ∀ i, (A i).IsHermitian) (hD : ∀ i, (D i)ᴴ = D i) (X Y : Plane n) :
    dotR X (work A D Y) = dotR (work A D X) Y := by
  rw [dot_comm (work A D X),work,work,dot_sum,dot_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [dot_comm Y,dotR,dotR,conjTranspose_mul,conjTranspose_mul,hD,(hA i).eq]
  rw [← Matrix.mul_assoc,Matrix.trace_mul_comm _ (D i)]
  simp only [Matrix.mul_assoc]

def E (i : Fin n) (j : Fin 2) : Plane n := Matrix.single i j 1
lemma testE (Y : Plane n) (i : Fin n) (j : Fin 2) :
    dotR (E i j) Y ^ 2 + dotR (I • E i j) Y ^ 2 = normSq (Y i j) := by
  simp [E,dotR,Matrix.smul_mul,Matrix.trace_single_mul,normSq_apply]
  <;> ring

lemma transferE (B : Matrix (Fin n) (Fin n) ℂ) (C : Two) (i : Fin n) (j : Fin 2) :
    ((E i j)ᴴ * (B * E i j * C)).trace = B i i * C j j := by
  rw [E,conjTranspose_single,star_one,Matrix.trace_single_mul,smul_eq_mul,one_mul]
  simp [Matrix.mul_apply, Matrix.single,ite_and]

lemma twirl (B : Matrix (Fin n) (Fin n) ℂ) (C : Two) :
    (∑ i : Fin n, ∑ j, ((E i j)ᴴ * (B * E i j * C)).trace) = B.trace * C.trace := by
  simp only [transferE]
  simp only [Matrix.trace,diag_apply,sum_mul,mul_sum]
  exact sum_comm

lemma ew (A : Family n) (D : Fin (n-1) → Two)
    (hA : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hD : ∀ i, (D i)ᴴ = D i) :
    (∑ i, ∑ j, en (work A D (E i j))) = ∑ b, en (D b) := by
  have h (Y : Plane n) : en (work A D Y) =
      ∑ a, ∑ b, (Yᴴ*((A a*A b)*Y*(D b*D a))).trace.re := by
    rw [en,← adj A D hA hD]
    unfold work
    simp only [dot_sum,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
    simp only [dotR]
  let mv (i : Fin n) (a b : Fin (n-1)) (j : Fin 2) :=
    ((E i j)ᴴ*((A a*A b)*E i j*(D b*D a))).trace.re
  simp_rw [h]
  rw [show (∑ i, ∑ j, ∑ a, ∑ b, mv i a b j) =
      ∑ a, ∑ b, ∑ i, ∑ j, mv i a b j by
        trans ∑ i, ∑ a, ∑ b, ∑ j, mv i a b j
        · exact sum_congr rfl fun i _ => by rw [sum_comm]; exact sum_congr rfl (fun a _ => sum_comm)
        · rw [sum_comm]; exact sum_congr rfl (fun a _ => sum_comm)]
  refine sum_congr rfl fun a _ => ?_
  simp only [mv,← re_sum,twirl,hg, en,dotR,hD]
  simp [ite_mul]

lemma frob (A : Family n) (D : Fin (n-1) → Two)
    (hA : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hD : ∀ i, (D i)ᴴ = D i)
    (Y : Fin k → Plane n) (h : ON Y) :
    (∑ a, en (work A D (Y a))) ≤ 2 * ∑ b, en (D b) := by
  have aux (i : Fin n) (j : Fin 2) :
      (∑ a, normSq (work A D (Y a) i j)) ≤ 2 * en (work A D (E i j)) := by
    have h1 := bessel Y h (work A D (E i j))
    have h2 := bessel Y h (work A D (I • E i j))
    have hI : work A D (I • E i j) = I • work A D (E i j) := by
      simp [work,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]
    simp only [← testE,adj A D hA hD,sum_add_distrib]
    have eq : en (work A D (I • E i j)) = en (work A D (E i j)) := by
      rw [hI,en_cmul,normSq_I,one_mul]
    linarith only [h1,h2,eq]
  rw [← ew A D hA hg hD]
  conv_lhs =>
    arg 2; ext a; rw [en_eq]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun j _ => aux i j
end
end QSpur

namespace QSpur
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
section
open scoped Matrix.Norms.Frobenius
lemma asFrob {J K : Type} [Fintype J] [Fintype K] (Y : Matrix J K ℂ) : en Y = ‖Y‖^2 := by
  rw [en_eq,Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [Complex.normSq_eq_norm_sq, Real.rpow_two]
lemma energy_bound (Y : Plane n) (hy : en Y = 1) : en (Yᴴ*Y) ≤ 1 := by
  have g := Matrix.frobenius_norm_mul Yᴴ Y
  rw [Matrix.frobenius_norm_conjTranspose,← sq,← asFrob,hy] at g
  rw [asFrob]
  nlinarith [norm_nonneg (Yᴴ*Y)]
end

lemma trH (Y : Plane n) (hy : en Y = 1) : (Yᴴ*Y).trace = 1 := by
  rw [← en_trace,hy,ofReal_one]
lemma split_norm (Y : Plane n) (hy : en Y = 1) : en (1 - Yᴴ*Y) ≤ 1 := by
  have a := energy_bound Y hy
  rw [en_sub]
  have e : en (1:Two) = 2 := by norm_num [en,dotR]
  rw [e, dotR,conjTranspose_one,Matrix.one_mul,trH Y hy]
  norm_num
  linarith

lemma comp_norm (Q : Plane n) (h : Qᴴ*Q=1) (D : Two) : en (Q*D*Qᴴ)=en D := by
  unfold en dotR
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc Q (Dᴴ*Qᴴ) Q, Matrix.mul_assoc Dᴴ,h,Matrix.mul_one]
  rw [Matrix.trace_mul_cycle,← Matrix.mul_assoc Qᴴ,h,Matrix.one_mul]

lemma tr_real (T : Two) (h : Tᴴ=T) : (T.trace.re:ℂ) = T.trace := by
  have p : conj T.trace = T.trace := by rw [← Complex.star_def, ← Matrix.trace_conjTranspose,h]
  have q := congrArg Complex.im p
  apply Complex.ext
  · rfl
  · simp only [conj_im] at q
    rw [ofReal_im]; linarith

lemma comp_herm (Q : Plane n) {B : Matrix (Fin n) (Fin n) ℂ} (h : B.IsHermitian) :
    (Qᴴ * B * Q)ᴴ = Qᴴ * B * Q := by
  rw [conjTranspose_mul,conjTranspose_mul,h.eq,conjTranspose_conjTranspose, Matrix.mul_assoc]

def drift (X H : Two) := -X.trace.re * ((tl X)*H).trace.re
lemma dform (X H : Two) (ht : H.trace = 1) :
    2 * drift X H ≤ (((1-H)*X).trace.re)^2 := by
  have q : ((tl X)*H).trace.re = (H*X).trace.re - X.trace.re / 2 := by
    rw [tl, Matrix.sub_mul, Matrix.smul_mul,Matrix.one_mul,Matrix.trace_sub,
      Matrix.trace_smul, ht, smul_eq_mul, mul_one, Matrix.trace_mul_comm _ H, sub_re]
    simp
  rw [drift,q,Matrix.sub_mul,Matrix.one_mul, Matrix.trace_sub, sub_re]
  nlinarith [sq_nonneg (H*X).trace.re]

lemma dsum (A : Family n) (Q Y : Plane n)
    (hA : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hq : Qᴴ*Q=1) (hy : en Y = 1) :
    (∑ i, drift (Qᴴ * A i * Q) (Yᴴ*Y)) ≤ 1/2 := by
  have ho : ON A := by
    intro i j
    rw [dotR,(hA _).eq,hg]
    split_ifs <;> simp
  let B := 1-Yᴴ*Y
  have g := bessel A ho (Q*B*Qᴴ)
  have e : (Q*B*Qᴴ)ᴴ=Q*B*Qᴴ := by simp [B,Matrix.mul_assoc]
  have d (i : Fin (n-1)) : dotR (Q*B*Qᴴ) (A i) = (B*(Qᴴ*A i*Q)).trace.re := by
    rw [dotR,e,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc B,Matrix.trace_mul_comm Q]
    simp only [Matrix.mul_assoc]
  simp_rw [d] at g
  rw [comp_norm Q hq] at g
  have p := sum_le_sum (s:=univ) (fun i _ => dform (Qᴴ * A i * Q) (Yᴴ*Y) (trH Y hy))
  rw [← mul_sum] at p
  have q := p.trans (g.trans (split_norm Y hy))
  linarith
end
end QSpur

theorem qubit_local_minimum_variation_energy {n k : ℕ} (A : QSpur.Family n) (D : Fin (n-1) → QSpur.Two)
    (hA : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hD : ∀ i, (D i).conjTranspose = D i)
    (Y : Fin k → QSpur.Plane n) (h : QSpur.ON Y) :
    (∑ a, QSpur.en (QSpur.work A D (Y a))) ≤ 2 * ∑ b, QSpur.en (D b) := by exact QSpur.frob A D hA hg hD Y h
