import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.QubitCompressionLossFlatPhaseBound
import AFTD.Kb.Tcs.QubitCompressionLossOffDiagonalUpperBound
import AFTD.Kb.Tcs.QubitPhaseQuadraticMean
import AFTD.Kb.Tcs.QubitCompressionLossDiagonalFamilyGe
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.Weight

/-!
# qubit_flat_phase_energy_bound

Topic: quantum   Node: 1d337249af96

Provenance: helper lemma. Helper for OP-3544, on the objective of arXiv:2612.14414 Eq. (3). IN-2187, experiment 65706.

Let n ≥ 3 and take n−1 Hermitian complex n by n matrices orthonormal for the trace pairing. Suppose qubit_compression_loss is at least 2/n on every orthonormal two-frame. For any zero-sum unit phases z, let C have zero diagonal and off-diagonal entries C_ab = ∑_k (z_b conjugate(z_k) + conjugate(z_a) z_k) ∑_i (A_i)_kk (A_i)_ab. The sum of |C_ab|² is at most 256 times the square of the sum of |(A_i)_ab|² over i and a ≠ b.
-/

namespace QMoment
open Matrix Complex Finset QFlat
open QAverage (phase chi num_pos Z phase_one parseval)
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000
variable {n : ℕ}
local notation "Vec" => Fin n → ℂ
local notation "SqM" => Matrix (Fin n) (Fin n) ℂ
local notation "Phs" => Fin n → Fin 4
local notation "Obs" => Fin (n-1) → Matrix (Fin n) (Fin n) ℂ

variable {A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ}

lemma regular (p : Phs) : reg (phase p) := by
  intro i
  have e := phase_one p i
  rw [normSq_eq_norm_sq] at e
  nlinarith [norm_nonneg (phase p i)]

def errorSq (X : SqM) (z p : Vec) :=
   2 * normSq (QFlat.J X p z) + normSq (H X p z)/2

lemma avg_term (X : SqM) (f : Fin n → Fin n → ℂ) (c : ℝ)
    (h : ∀ a b, normSq (f a b) ≤ c) :
    ∑ p : Phs, normSq (∑ a, ∑ b, P (phase p) a b * f a b * off X a b) ≤
      (QAverage.num n:ℝ)*(c*QFlat.wt X) := by
  let Y : SqM := Matrix.of fun a b => f a b * off X a b
  have d : ∀ i, Y i i = 0 := by simp [Y,off_diag]
  simp only [mul_assoc]
  change (∑ p, normSq (Z Y p)) ≤ _
  rw [parseval _ d]
  apply mul_le_mul_of_nonneg_left _ (num_pos _).le
  unfold QFlat.wt
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  simp only [Y,Matrix.of_apply,normSq_mul]
  exact mul_le_mul_of_nonneg_right (h a b) (normSq_nonneg _)

lemma avg_err (X : SqM) (z : Vec) (hz : reg z) :
    (∑ p : Phs, errorSq X z (phase p)) ≤ (QAverage.num n:ℝ) * (4*QFlat.wt X) := by
  have j : ∑ p : Phs, normSq (QFlat.J X (phase p) z) ≤ (QAverage.num n:ℝ)*(1*QFlat.wt X) :=
    avg_term X (fun _ k => z k) 1 (by intros; simp [normSq_eq_norm_sq,hz _])
  have d : ∑ p : Phs, normSq (H X (phase p) z) ≤ (QAverage.num n:ℝ)*(4*QFlat.wt X) := by
    apply avg_term X (fun i k => 1 - conj (z i) * z k) 4
    intro i k
    have e := norm_sub_le (1:ℂ) (conj (z i) * z k)
    simp only [norm_one,norm_mul,norm_conj,hz i,hz k] at e
    rw [normSq_eq_norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) e _).trans (by norm_num)
  simp only [errorSq,sum_add_distrib,← mul_sum,← sum_div]
  linarith

lemma frame_exact (p z : Vec) (s : ℝ) (hp : reg p) (hz : reg z) (hs : s*s*(n:ℝ)=1)
    (X : SqM) (hX : X.IsHermitian) :
    (n:ℝ)^2 * Qval X p z s = 2 * normSq (∑ k, z k * X k k) +
      4 * (QFlat.J X p z * conj (∑ k, z k * X k k)).re + errorSq X z p := by
  have hY : ((Q p z s)ᴴ * X * Q p z s).IsHermitian := by
    simp [Matrix.IsHermitian,Matrix.conjTranspose_mul,hX.eq,Matrix.mul_assoc]
  have hy : ((Q p z s)ᴴ * X * Q p z s) 1 0 = conj (((Q p z s)ᴴ * X * Q p z s) 0 1) :=
    (hY.apply 1 0).symm
  obtain ⟨h01,h00⟩ := Q_block p z s hp hz X
  have f : (n:ℝ)^2 * ((s*s)*(s*s)) = 1 := by
    linear_combination (s*s*n+1)*hs
  unfold Qval errorSq
  dsimp only
  rw [hy,normSq_conj,h00,h01,add_comm (∑ k, z k * X k k) (QFlat.J X p z)]
  simp only [normSq_mul,normSq_ofReal,normSq_add]
  generalize (∑ k, z k * X k k) = L
  linear_combination
    (normSq (H X p z)/2 + 2*(normSq (QFlat.J X p z) + normSq L + 2*(QFlat.J X p z * conj L).re))*f

lemma lower_err (hn : 3 ≤ n) (h : herm A) (g : gram A) (hl : large A)
    (z p : Vec) (hz : reg z) (h0 : zero z) (hp : reg p) :
    0 ≤ 4*(QFlat.val A z p).re + ∑ j, errorSq (A j) z p := by
  let s := (Real.sqrt n)⁻¹
  have pn : 0 < (n:ℝ) := by positivity
  have hs : s*s*(n:ℝ)=1 := by
    unfold s; rw [← mul_inv,Real.mul_self_sqrt pn.le,inv_mul_cancel₀ pn.ne']
  have f : qubit_compression_loss A (Q p z s) = ∑ j, Qval (A j) p z s := by
    simp only [qubit_compression_loss,in1920_tl_normsq,Qval]
  have q := mul_le_mul_of_nonneg_left (hl _ (Q_frame p z s hp hz hs h0)) (sq_nonneg (n:ℝ))
  rw [show (n:ℝ)^2*(2/(n:ℝ)) = 2*n by field_simp,f,mul_sum] at q
  have r := q.trans_eq (sum_congr rfl (fun j _ => frame_exact p z s hp hz hs (A j) (h j)))
  simp only [sum_add_distrib,← mul_sum,← Complex.re_sum] at r
  have d := diag_bound h g z hz
  unfold QFlat.val checkdiag
  unfold checkdiag at d
  linarith


def coeff (A : Obs) (z : Vec) : SqM :=
  Matrix.of fun a b => if a=b then 0 else test a b (edge A a b) z

lemma coeff_diag (A : Obs) (z : Vec) (i : Fin n) : coeff A z i i = 0 := by simp [coeff]

def term (A : Obs) (z : Vec) (p : Phs) (a b : Fin n) :=
  ∑ i, P (phase p) a b * z b * off (A i) a b * conj (checkdiag A z i)

lemma coeff_eval (h : herm A) (z : Vec) (p : Phs) :
    Z (coeff A z) p = QFlat.val A z (phase p) + conj (QFlat.val A z (phase p)) := by
  have t : QFlat.val A z (phase p) = ∑ a, ∑ b, term A z p a b := by
    simp only [QFlat.val,term,QFlat.J,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_comm
  rw [t]
  simp only [map_sum]
  rw [sum_comm (f:=fun a b => conj (term A z p a b)),← sum_add_distrib]
  unfold Z
  refine sum_congr rfl fun a _ => ?_
  simp only [map_sum,← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases ab : a=b
  · subst b; simp [coeff,term,off_diag]
  simp only [coeff,Matrix.of_apply,if_neg ab,test,edge,QFlat.weight,mul_sum]
  rw [sum_comm]
  simp only [term,map_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [P,chi,checkdiag,map_mul,map_sum,starRingEnd_self_apply,conj_diag h,
    off_sym h,off,if_neg ab,if_neg (Ne.symm ab),show conj (A i b a) = A i a b from (h i).apply _ _,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  ring

lemma upper_norm (hn : 3 ≤ n) (h : herm A) (g : gram A) (hl : large A)
    (z : Vec) (hz : reg z) (h0 : zero z) (p : Phs) :
    ‖Z (coeff A z) p‖ ≤ (Z (coeff A z) p).re + ∑ i, errorSq (A i) z (phase p) := by
  have q := lower_err hn h g hl z _ hz h0 (regular p)
  have eq : Z (coeff A z) p = ((2 * (QFlat.val A z (phase p)).re : ℝ):ℂ) := by
    rw [coeff_eval h]; apply Complex.ext <;> simp <;> ring
  rw [eq,ofReal_re,norm_real,Real.norm_eq_abs]
  refine abs_le.mpr ⟨by linarith,le_add_of_nonneg_right ?_⟩
  exact sum_nonneg fun i _ => add_nonneg (mul_nonneg (by norm_num) (normSq_nonneg _))
    (div_nonneg (normSq_nonneg _) (by norm_num))

lemma frame_sum (hn : 3 ≤ n) (h : herm A) (g : gram A) (hl : large A)
    (z : Vec) (hz : reg z) (h0 : zero z) :
    ∑ a, ∑ b, normSq (coeff A z a b) ≤ 256*(mass A)^2 := by
  have k := sum_le_sum (s:=univ) fun p _ => upper_norm hn h g hl z hz h0 p
  rw [sum_add_distrib,← Complex.re_sum,QMoment.centered _ (coeff_diag A z),zero_re,zero_add,sum_comm] at k
  have u := k.trans (sum_le_sum (fun i _ => avg_err (A i) z hz))
  simp only [← mul_sum] at u
  apply le_of_mul_le_mul_left _ (pow_pos (num_pos n) 2)
  apply (qubit_phase_quadratic_mean n _ (coeff_diag A z)).trans
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) u 2)
    (show (0:ℝ) ≤ 16 by norm_num)).trans_eq (by unfold mass; ring)
end
end QMoment

theorem qubit_flat_phase_energy_bound (n : ℕ) (hn : 3 ≤ n)
    (A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ)
    (hH : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i * A j).trace = if i=j then 1 else 0)
    (hl : ∀ Q : Matrix (Fin n) (Fin 2) ℂ, Q.conjTranspose * Q = 1 →
      2/(n:ℝ) ≤ qubit_compression_loss A Q)
    (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ = 1) (h0 : ∑ i, z i = 0) :
    ∑ a, ∑ b, Complex.normSq (QMoment.coeff A z a b) ≤ 256*(QFlat.mass A)^2 := by
  exact QMoment.frame_sum hn hH hg hl z hz h0
