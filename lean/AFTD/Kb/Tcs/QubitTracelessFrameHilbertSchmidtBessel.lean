import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G

/-!
# qubit_traceless_frame_hilbert_schmidt_bessel

Topic: quantum   Node: 176ee451f7bd

Provenance: helper lemma. OP-3544, IN-2261. Theorem 1 and equations (3) and (7) of arXiv:2612.14414 give a zero-loss guarantee for at most n−2 Hermitian matrices and use local variations of the loss. The paper does not give the worst loss at a local minimum in the critical dimension. Companion estimates for the critical local minima result. Experiment 67078.

For any finite real orthonormal family X of rectangular complex matrices and any same-sized matrix Y, the sum of the squared real trace pairings with Y is at most the squared Frobenius norm of Y. QSpur.ON uses the real part of the trace of the adjoint times the other matrix.
-/

namespace QSpur
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {J K L : Type} [Fintype J] [Fintype K] [Fintype L]

abbrev Two := Matrix (Fin 2) (Fin 2) ℂ
abbrev Plane (n : ℕ) := Matrix (Fin n) (Fin 2) ℂ
abbrev Family (n : ℕ) := Fin (n-1) → Matrix (Fin n) (Fin n) ℂ

def dotR (X Y : Matrix J K ℂ) : ℝ := (Xᴴ * Y).trace.re
def en (X : Matrix J K ℂ) := dotR X X
def tl (X : Two) := X - (X.trace / 2) • (1:Two)
def loss (X : Two) := en (tl X)
lemma asSum (A : L → Matrix J J ℂ) (Q : Matrix J (Fin 2) ℂ) :
    qubit_compression_loss A Q = ∑ i, loss (Qᴴ * A i * Q) := rfl

lemma dot_comm (X Y : Matrix J K ℂ) : dotR X Y = dotR Y X := by
  rw [dotR,dotR,← conj_re (Yᴴ*X).trace,← Complex.star_def, ← Matrix.trace_conjTranspose]
  simp

lemma dot_smul (r : ℝ) (X Y : Matrix J K ℂ) : dotR (r • X) Y = r * dotR X Y := by
  simp [dotR, Matrix.smul_mul, Complex.real_smul]
lemma dot_smul' (r : ℝ) (X Y : Matrix J K ℂ) : dotR X (r • Y) = r * dotR X Y := by
  rw [dot_comm, dot_smul,dot_comm]
lemma dot_cmul (r : ℝ) (X Y : Matrix J K ℂ) : dotR X ((r:ℂ) • Y) = r * dotR X Y := by
  simp [dotR, Matrix.mul_smul]

lemma dot_add (X Y Z : Matrix J K ℂ) : dotR X (Y+Z) = dotR X Y + dotR X Z := by
  simp [dotR,Matrix.mul_add]
lemma dot_sub (X Y Z : Matrix J K ℂ) : dotR X (Y-Z) = dotR X Y - dotR X Z := by
  simp [dotR,Matrix.mul_sub]
lemma dot_sum (X : Matrix J K ℂ) (Y : L → Matrix J K ℂ) :
    dotR X (∑ i, Y i) = ∑ i, dotR X (Y i) := by
  simp [dotR,Matrix.mul_sum]

lemma en_sub (X Y : Matrix J K ℂ) :
    en (X-Y) = en X + en Y - 2 * dotR X Y := by
  rw [en, dot_sub, dot_comm, dot_sub, dot_comm (X-Y) Y, dot_sub, dot_comm Y X]
  unfold en
  ring

lemma en_add (X Y : Matrix J K ℂ) :
    en (X+Y) = en X + en Y + 2 * dotR X Y := by
  rw [en, dot_add, dot_comm, dot_add, dot_comm (X+Y) Y, dot_add, dot_comm Y X]
  unfold en
  ring

lemma en_smul (r : ℝ) (Y : Matrix J K ℂ) : en (r • Y) = r^2 * en Y := by
  rw [en,dot_smul,dot_smul',en]
  ring

lemma en_cmul (r : ℂ) (Y : Matrix J K ℂ) : en (r • Y) = normSq r * en Y := by
  simp only [en,dotR,conjTranspose_smul,Complex.star_def, Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,← normSq_eq_conj_mul_self,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
  rw [mul_comm r, ← normSq_eq_conj_mul_self,Complex.re_ofReal_mul]

lemma en_trace (X : Matrix J K ℂ) : (en X:ℂ) = (Xᴴ * X).trace := by
  have h : conj (Xᴴ*X).trace = (Xᴴ*X).trace := by
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose]; simp
  apply Complex.ext
  · rfl
  · have e := congrArg Complex.im h
    simp only [conj_im] at e
    simp only [ofReal_im]; linarith

lemma en_eq (X : Matrix J K ℂ) : en X = ∑ i, ∑ j, normSq (X i j) := by
  apply Complex.ofReal_injective
  rw [en_trace,sum_comm]
  simp [Matrix.trace, Matrix.mul_apply, normSq_eq_conj_mul_self,Complex.ofReal_sum]

lemma en_nn (X : Matrix J K ℂ) : 0 ≤ en X := by
  rw [en_eq]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => normSq_nonneg _

lemma en_pos (X : Matrix J K ℂ) (hx : X ≠ 0) : 0 < en X := by
  rw [en_eq]
  by_contra! hn
  have he : ∑ i, ∑ j, normSq (X i j) = 0 :=
    le_antisymm hn (sum_nonneg fun _ _ => sum_nonneg fun _ _ => normSq_nonneg _)
  apply hx
  ext i j
  have hi := (sum_eq_zero_iff_of_nonneg (fun a _ =>
    sum_nonneg (s := univ) (f := fun b => normSq (X a b)) (fun _ _ => normSq_nonneg _))).mp
      he i (mem_univ _)
  have hj := (sum_eq_zero_iff_of_nonneg (fun a _ => normSq_nonneg (X i a))).mp hi j (mem_univ _)
  simpa using hj

def ON [DecidableEq L] (X : L → Matrix J K ℂ) := ∀ i j, dotR (X i) (X j) = if i=j then 1 else 0

lemma one_en [DecidableEq L] {X : L → Matrix J K ℂ} (h : ON X) (i : L) : en (X i) = 1 := by
  simpa [en] using h i i

lemma bessel [DecidableEq L] (X : L → Matrix J K ℂ) (h : ON X) (Y : Matrix J K ℂ) :
    ∑ i, dotR Y (X i) ^ 2 ≤ en Y := by
  let V := ∑ i, dotR Y (X i) • X i
  have p : ∀ i, dotR (X i) V = dotR Y (X i) := by
    intro i
    simp [V,dot_sum,dot_smul',h i]
  have e : en V = dotR Y V := by
    change dotR V V = _
    conv_lhs => rhs; unfold V
    conv_rhs => rhs; unfold V
    rw [dot_sum,dot_sum]
    exact sum_congr rfl (fun i _ => by rw [dot_smul',dot_comm V, p, dot_smul'])
  have g := en_nn (Y-V)
  rw [en_sub,e] at g
  have v : dotR Y V = ∑ i, dotR Y (X i)^2 := by simp [V, dot_sum, dot_smul',sq]
  linarith only [g,v]

lemma cauchy (X Y : Matrix J K ℂ) (h : en X = 1) : dotR X Y ^ 2 ≤ en Y := by
  have g := en_nn (Y - dotR X Y • X)
  rw [en_sub,en_smul,h,dot_smul',dot_comm Y X] at g
  linarith

lemma tl_add (X Y : Two) : tl (X+Y) = tl X + tl Y := by
  simp only [tl,Matrix.trace_add,add_div,add_smul]
  abel
lemma tl_smul (z : ℂ) (X : Two) : tl (z • X) = z • tl X := by
  simp only [tl, Matrix.trace_smul, smul_eq_mul, mul_div_assoc,smul_sub,smul_smul]
lemma loss_smul (z : ℂ) (X : Two) : loss (z • X) = normSq z * loss X := by
  rw [loss,tl_smul,en_cmul,loss]
lemma tl_tr (X : Two) : (tl X).trace = 0 := by
  simp [tl]
  <;> ring
lemma tl_herm (X : Two) (h : Xᴴ=X) : (tl X)ᴴ = tl X := by
  have q : conj X.trace = X.trace := by rw [← Complex.star_def, ← Matrix.trace_conjTranspose,h]
  simp [tl,h,q]
lemma tl_zero (z : ℂ) : tl (z • (1:Two)) = 0 := by
  simp [tl, mul_div_cancel_right₀]

lemma tl_inner (X Y : Two) (hx : Xᴴ=X) : dotR (tl X) (tl Y) = ((tl X)*Y).trace.re := by
  rw [dotR, tl_herm X hx]
  conv_lhs => arg 1; arg 1; rhs; unfold tl
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,tl_tr]
  simp

lemma tl_sq (X : Two) (hx : Xᴴ=X) : tl X * tl X = ((loss X : ℂ)/2) • (1:Two) := by
  rw [loss,en_trace,tl_herm _ hx]
  generalize hh : tl X = Y
  have tr : Y 1 1 = -Y 0 0 := by
    have h := tl_tr X
    rw [hh,Matrix.trace,Fin.sum_univ_two] at h
    exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h)
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two,tr] <;> ring
end
end QSpur

theorem qubit_traceless_frame_hilbert_schmidt_bessel {J K L : Type} [Fintype J] [Fintype K] [Fintype L] [DecidableEq L]
    (X : L → Matrix J K ℂ) (h : QSpur.ON X) (Y : Matrix J K ℂ) :
    ∑ i, QSpur.dotR Y (X i) ^ 2 ≤ QSpur.en Y := by exact QSpur.bessel X h Y
