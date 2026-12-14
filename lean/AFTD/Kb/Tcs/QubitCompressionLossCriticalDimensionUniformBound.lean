import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLossOffDiagonalUpperBound
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.QubitCompressionLossCommutingFamilyGe
import AFTD.Kb.Tcs.QubitCompressionLossUnitaryConj
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.Code

/-!
# qubit_compression_loss_critical_dimension_uniform_bound

Topic: quantum   Node: 39761b85c0b7

Provenance: original. Related work: OP-3544, using arXiv:2612.14414 Equation (3) at m = n−1, the first dimension outside its exact compression theorem. The upper bound from a uniformly random frame is 3/(n+1) for these normalized inputs. See also experiment 60559.

For every n ≥ 3 and every family A of n−1 traceless Hermitian complex n by n matrices satisfying trace(A j * A j) = 1 for each j, there exists a complex n by 2 matrix Q with QᴴQ = I and qubit_compression_loss A Q at most 2/n + (n−2)²/(n²(n−1)). No orthogonality between different matrices is assumed.
-/

namespace QAverage
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {n m : ℕ}
local notation "V" => Fin n → ℂ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Fam" => Fin m → Matrix (Fin n) (Fin n) ℂ
local notation "Code" => Fin n → Fin 4
variable {A : Fin m → Matrix (Fin n) (Fin n) ℂ}

lemma first (hn : 3 ≤ n) (hm : 1 ≤ m) (h : herm A) (q : normed A) (t : zero A) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, Uᴴ*U=1 ∧ mass (act A U) ≤ (m:ℝ)-1 := by
  let a : Fin m := ⟨0,hm⟩
  obtain ⟨U,hu,d⟩ := in1920c_simdiag (m:=1) n (fun _ => A a) (fun _ => h a) (fun _ _ => rfl)
  obtain ⟨x,hx⟩ := d 0
  obtain ⟨hh,hq,_⟩ := act_all h q t U hu
  have e := entry_total _ (hh a) (hq a)
  have z : ∑ i, normSq (act A U a i i) = 1 := by
    change act A U a = Matrix.diagonal x at hx
    rw [hx] at e ⊢
    rw [← e]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single i]
    · intro j _ hj; simp [Matrix.diagonal_apply,Ne.symm hj]
    · simp
  have l := single_le_sum (f:=fun j => ∑ i, normSq (act A U j i i))
    (fun j _ => sum_nonneg fun _ _ => normSq_nonneg _) (mem_univ a)
  change _ ≤ diag (act A U) at l
  rw [z] at l
  exact ⟨U,hu,by linarith [total hh hq]⟩
end
end QAverage

theorem qubit_compression_loss_critical_dimension_uniform_bound (n : ℕ) (hn : 3 ≤ n)
    (A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ)
    (hH : ∀ j, (A j).IsHermitian) (ht : ∀ j, (A j).trace = 0)
    (hq : ∀ j, (A j * A j).trace = 1) :
    ∃ Q : Matrix (Fin n) (Fin 2) ℂ, Q.conjTranspose * Q = 1 ∧
      qubit_compression_loss A Q ≤ 2/(n:ℝ) + ((n:ℝ)-2)^2 / ((n:ℝ)^2 * ((n:ℝ)-1)) := by
  obtain ⟨U,hu,e⟩ := QAverage.first (A:=A) hn (by omega) hH hq ht
  obtain ⟨hh,hq',ht'⟩ := QAverage.act_all (A:=A) hH hq ht U hu
  obtain ⟨Q,hf,b⟩ := qubit_compression_loss_off_diagonal_upper_bound n _ hn _ hh ht' hq'
  obtain ⟨fr,eq⟩ := QAverage.liftQ A U hu Q hf
  refine ⟨U*Q,fr,?_⟩
  rw [eq]
  have p : (3:ℝ) ≤ n := by exact_mod_cast hn
  have r : (0:ℝ)<n := by positivity
  have s : (0:ℝ)<n-1 := by linarith
  rw [Nat.cast_sub (by omega),Nat.cast_one] at e b
  change (n:ℝ)^2 * ((n:ℝ)-1) * qubit_compression_loss (QAverage.act A U) Q ≤
    2 * (n:ℝ) * ((n:ℝ)-1) + ((n:ℝ)-2) * QAverage.mass (QAverage.act A U) at b
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^2*((n:ℝ)-1) by positivity)
  rw [mul_add,mul_div_cancel₀ _ (show (n:ℝ)^2*((n:ℝ)-1) ≠ 0 by positivity)]
  rw [show (n:ℝ)^2*((n:ℝ)-1)*(2/(n:ℝ))=2*n*((n:ℝ)-1) by field_simp]
  nlinarith only [b,mul_le_mul_of_nonneg_left e (show 0 ≤ (n:ℝ)-2 by linarith)]
