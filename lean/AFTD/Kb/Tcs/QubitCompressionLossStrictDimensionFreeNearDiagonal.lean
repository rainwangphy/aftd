import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.QubitCompressionLossFlatPhaseBound
import AFTD.Kb.Tcs.QubitCompressionLossStrictNearDiagonal
import AFTD.Kb.Tcs.QubitCompressionLossOffDiagonalUpperBound
import AFTD.Kb.Tcs.QubitCompressionLossUnitaryConj
import AFTD.Kb.Tcs.QubitFlatPhaseEnergyBound
import AFTD.Kb.Tcs.QubitPermutedPhaseCovariance
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.F

/-!
# qubit_compression_loss_strict_dimension_free_near_diagonal

Topic: quantum   Node: 32a0c856b31d

Provenance: original. Related work: OP-3544. The exact scalar-compression threshold and diagonal example in arXiv:2612.14414, Eq. (3) and Proposition 3, motivate the critical case. Strengthens qubit_compression_loss_strict_near_diagonal. IN-2187, experiments 65706 and 65730.

For every natural number n ≥ 4 and every family A of n−1 traceless Hermitian complex n by n matrices with trace(A i * A j) equal to 1 when i=j and 0 otherwise, assume that 129 times the sum of the squared moduli of all off-diagonal entries of all matrices is strictly less than 1. If there are two matrices of the family that do not commute, then some complex n by 2 matrix Q satisfies Qᴴ Q = I and qubit_compression_loss A Q < 2/n.
-/

namespace QMoment
open Matrix Complex Finset QFlat
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000
variable {n : ℕ}
local notation "Vec" => Fin n → ℂ
local notation "SqM" => Matrix (Fin n) (Fin n) ℂ
local notation "Phs" => Fin n → Fin 4
local notation "Obs" => Fin (n-1) → Matrix (Fin n) (Fin n) ℂ

local notation "Perms" => Equiv.Perm (Fin n)
local notation "NP" => (Fintype.card (Equiv.Perm (Fin n)) : ℂ)
variable {a b k l : Fin n} {z : Fin n → ℂ}

variable {A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ}
def vec (A : Obs) (a b : Fin n) := fun i => off (A i) a b
def mono (A : Obs) (a b : Fin n) := ∑ i, normSq (vec A a b i)
def cross (A : Obs) (a b : Fin n) := ∑ k, normSq (comb A (vec A a b) k k)

lemma mono_sum (A : Obs) : ∑ a, ∑ b, mono A a b = mass A := by
  unfold mass QFlat.wt mono vec
  rw [sum_comm (s:=univ (α:=Fin (n-1)))]
  exact sum_congr rfl fun _ _ => sum_comm

lemma mono_le (h : herm A) (g : gram A) (a b : Fin n) :
    mono A a b ≤ cross A a b + mono A a b*mass A := by
  have e : mono A a b = ∑ k, ∑ l, normSq (comb A (vec A a b) k l) :=
    (energy h g _).symm
  nth_rw 1 [e]
  rw [← mono_sum,mul_sum]
  unfold cross
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have z : normSq (comb A (vec A a b) k k) =
      ∑ l, if k=l then normSq (comb A (vec A a b) k l) else 0 := by simp
  rw [z,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  by_cases kl : k=l
  · rw [if_pos kl]
    exact le_add_of_nonneg_right (mul_nonneg (sum_nonneg fun _ _ => normSq_nonneg _)
      (sum_nonneg fun _ _ => normSq_nonneg _))
  rw [if_neg kl,zero_add]
  have q := cs (vec A a b) (vec A k l)
  simpa only [comb,mono,vec,off,if_neg kl] using q

lemma cross_bound (hn : 4 ≤ n) (t : traceless A) (st : stationary A)
    (hz : reg z) (h0 : zero z) (h2 : ∑ i, (z i)^2 = 0) (a b : Fin n) :
    2*(Fintype.card (Equiv.Perm (Fin n)) : ℝ)*cross A a b ≤
      ∑ σ : Perms, normSq (coeff A (z ∘ σ) a b) := by
  by_cases ab : a=b
  · subst b; simp [cross,comb,vec,off,coeff_diag]
  have e : ∀ k, comb A (vec A a b) k k = edge A a b k := by
    intro k; simp [vec,comb,edge,off,ab,mul_comm]
  simpa only [cross,e,coeff,Matrix.of_apply,if_neg ab] using
    cov_lower hn ab hz h0 h2 (edge A a b) (edge_zero t a b) (st a b ab)

lemma cross_sum (hn : 4 ≤ n) (h : herm A) (g : gram A) (t : traceless A)
    (st : stationary A) (hl : large A) :
    ∑ a, ∑ b, cross A a b ≤ 128*(mass A)^2 := by
  obtain ⟨z,hz,h0,h2⟩ := roots hn
  have u := sum_le_sum (s:=univ) fun a _ => sum_le_sum (s:=univ) fun b _ =>
    cross_bound hn t st hz h0 h2 a b
  simp only [← mul_sum] at u
  have v := sum_le_sum (s:=univ) fun σ (_ : σ ∈ (univ : Finset (Equiv.Perm (Fin n)))) =>
    frame_sum (by omega) h g hl (z ∘ σ) (fun i => hz _) ((Equiv.sum_comp σ z).trans h0)
  rw [sum_comm,sum_const,card_univ,nsmul_eq_mul] at v
  simp_rw [sum_comm (s:=univ (α:=Equiv.Perm (Fin n))) (t:=univ (α:=Fin n))] at v
  apply le_of_mul_le_mul_left _ (show 0<2*(Fintype.card (Equiv.Perm (Fin n)):ℝ) by positivity)
  exact (u.trans v).trans_eq (by ring)

lemma uniform_gap (hn : 4 ≤ n) (h : herm A) (g : gram A) (t : traceless A)
    (st : stationary A) (hl : large A) : mass A = 0 ∨ 1 ≤ 129 * mass A := by
  have e := sum_le_sum (s:=univ) fun a _ => sum_le_sum (s:=univ) fun b _ => mono_le h g a b
  simp only [sum_add_distrib,← sum_mul,mono_sum] at e
  have s := cross_sum hn h g t st hl
  rcases (mass_nn A).eq_or_lt with w|w
  · exact Or.inl w.symm
  right
  apply le_of_mul_le_mul_left _ w
  linarith

lemma local_uniform (hn : 4 ≤ n) (h : herm A) (g : gram A) (t : traceless A) (hl : large A)
    (he : 129 * mass A < 1) : ∀ i j, A i * A j = A j * A i := by
  have cont : Continuous (fun U => diagMass (changeBasis A U)) := by
    unfold diagMass changeBasis
    fun_prop
  obtain ⟨U,hU,hm⟩ := (compact n).exists_isMaxOn ⟨1,by simp⟩ cont.continuousOn
  change Uᴴ * U = 1 at hU
  have hu : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  let F := changeBasis A U
  have mx : ∀ V' : Matrix (Fin n) (Fin n) ℂ, V'ᴴ * V' = 1 →
      diagMass (changeBasis A V') ≤ diagMass F := by
    intro V' q
    exact hm q
  have st : stationary F := by
    apply stat (changeH h U)
    intro V' q
    have p := mx (U*V') (by rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ U,hU,Matrix.one_mul,q])
    have e : changeBasis F V' = changeBasis A (U * V') := by
      funext i; simp only [F,changeBasis,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [e]; exact p
  have le : mass F ≤ mass A := by
    have z := mx 1 (by simp)
    have z' : diagMass A ≤ diagMass F := by
      rw [show changeBasis A 1 = A by funext i; simp [changeBasis]] at z
      exact z
    have a := sum_diag_mass h g
    have b : mass F + diagMass F = _ := sum_diag_mass (changeH h U) (changeG g U hU)
    linarith
  have ft : traceless F := by
    intro i
    unfold F changeBasis
    rw [Matrix.trace_mul_cycle,hu,Matrix.one_mul,t i]
  have fl : large F := by
    intro Q' q
    unfold F changeBasis
    rw [qubit_compression_loss_unitary_conj]
    apply hl
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ U,hU,Matrix.one_mul,q]
  have z := (uniform_gap hn (changeH h U) (changeG g U hU) ft st fl).resolve_right
    (not_le.mpr (lt_of_le_of_lt (mul_le_mul_of_nonneg_left le (by positivity)) he))
  intro i j
  have eq := congrArg (fun X => U * X * Uᴴ) (comm_zero z i j)
  have simplify : ∀ k l, U * (F k * F l) * Uᴴ = A k * A l := by
    intro k l
    calc
      _ = (U*Uᴴ) * A k * (U*Uᴴ) * A l * (U*Uᴴ) := by simp only [F,changeBasis,Matrix.mul_assoc]
      _ = _ := by simp [hu]
  exact (simplify _ _).symm.trans (eq.trans (simplify _ _))
end
end QMoment

theorem qubit_compression_loss_strict_dimension_free_near_diagonal (n : ℕ) (hn : 4 ≤ n)
    (A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ)
    (hH : ∀ j, (A j).IsHermitian) (ht : ∀ j, (A j).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (he : 129 * (∑ i, ∑ a, ∑ b, Complex.normSq (if a = b then 0 else A i a b)) < 1)
    (hc : ∃ i j, A i * A j ≠ A j * A i) :
    ∃ Q : Matrix (Fin n) (Fin 2) ℂ, Q.conjTranspose * Q = 1 ∧
      qubit_compression_loss A Q < 2/(n:ℝ) := by
  by_contra! no
  obtain ⟨i,j,ne⟩ := hc
  exact ne (QMoment.local_uniform hn hH hg ht no he i j)
