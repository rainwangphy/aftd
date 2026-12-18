import AFTD.Prelude
import AFTD.Kb.Tcs.QubitSymmetricTracelessMomentMap
import AFTD.Kb.Tcs.QubitCompressionLossStrictNearDiagonal
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# qubit_symmetric_support_fourth_moment_deficit

Topic: quantum   Node: d42488712e9e

Provenance: original. Related work: OP-3544 and arXiv:2612.14414, equation (3). Counterexample to the proposed bound nD ≤ n−T at a global diagonal minimum, where T adds the normalized identity to the fourth moment. This auxiliary bound is separate from the paper. Experiment 67087.

For natural numbers r≥7 and n with 2n=r(r+1), there exist n−1 traceless trace-orthonormal Hermitian complex n by n matrices A. Write t=1/2−1/r. The sum over ordered pairs i,j of the real parts of tr(A_i A_j A_i A_j) equals (n−1)t. Furthermore n−(2−1/n+(n−1)t) is strictly below t r², and for every unitary U, t r² is at most n times the sum of squared moduli of the diagonal entries of all Uᴴ A_i U.
-/

namespace QSymm
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {m n : ℕ}
abbrev Col (m : ℕ) := Matrix (J m) Unit ℂ
def colN (Y : Col m) := ∑ i, normSq (Y i ())
lemma colC (Y : Col m) : (colN Y:ℂ) = (Yᴴ*Y) () () := by
  simp [colN,normSq_eq_conj_mul_self,Matrix.mul_apply,ofReal_sum]
lemma colT (Y : Col m) : (Y*Yᴴ).trace = (colN Y:ℂ) := by
  rw [Matrix.trace_mul_comm,colC]
  simp [Matrix.trace]
lemma small (Y : Col m) (a : Idx m) :
    ((Yᴴ*(B m a * (Y*Yᴴ) * B m a))*Y) () () =
      (normSq ((Yᴴ*B m a*Y) () ()):ℂ) := by
  have e : Yᴴ*(B m a * (Y*Yᴴ) * B m a)*Y =
      (Yᴴ*B m a*Y)ᴴ * (Yᴴ*B m a*Y) := by
    simp [conjTranspose_mul,(hermB a).eq,Matrix.mul_assoc]
  rw [e,normSq_eq_conj_mul_self, Matrix.mul_apply]
  simp

lemma phi_out (hm : 0< m) (Y : Col m) :
    phi (Y*Yᴴ) = (1/2:ℂ) • (Yᵀᴴ*Yᵀ) +
    ((colN Y:ℂ)/2) • (1:Mat m) - (1/((m:ℂ)+1)) • (Y*Yᴴ) := by
  ext i j
  rw [act hm,colT]
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    transpose_apply,conjTranspose_apply,Complex.star_def]
  simp [kd,Matrix.one_apply]
  split_ifs <;> ring

lemma formula (hm : 0< m) (Y : Col m) :
    (∑ a, normSq ((Yᴴ * B m a * Y) () ())) =
      fac m * colN Y ^ 2 + normSq ((Yᵀ * Y) () ()) / 2 := by
  apply Complex.ofReal_injective
  rw [ofReal_sum]
  have e : (∑ a, (normSq ((Yᴴ*B m a*Y) () ()):ℂ)) =
      (Yᴴ*phi (Y*Yᴴ)*Y) () () := by
    simp only [phi,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply,small]
  have a : (Yᴴ*(Yᵀᴴ*Yᵀ)*Y) () () = (normSq ((Yᵀ*Y) () ()):ℂ) := by
    have h : Yᴴ*(Yᵀᴴ*Yᵀ)*Y = (Yᵀ*Y)ᴴ * (Yᵀ*Y) := by simp [Matrix.mul_assoc]
    rw [h,normSq_eq_conj_mul_self, Matrix.mul_apply]
    simp
  have b : (Yᴴ*(Y*Yᴴ)*Y) () () = (colN Y:ℂ)^2 := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (Yᴴ*Y), Matrix.mul_apply,colC]
    simp [sq]
  rw [e,phi_out hm]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_one,Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,smul_eq_mul,
    a,b, ←colC]
  unfold fac
  push_cast
  ring

def column (X : Matrix (J m) (Fin n) ℂ) (j : Fin n) : Col m :=
  Matrix.of fun i _ => X i j
lemma entry_col (X : Matrix (J m) (Fin n) ℂ) (j : Fin n) (H : Mat m) :
    (Xᴴ * H * X) j j = ((column X j)ᴴ * H * column X j) () () := by
  simp [Matrix.mul_apply,column]

lemma power (X : Matrix (J m) (Fin n) ℂ) (h : X*Xᴴ = 1) :
    ∑ j, colN (column X j) = (m:ℝ)+1 := by
  apply Complex.ofReal_injective
  have e : (Xᴴ*X).trace = ((m:ℂ)+1) := by rw [Matrix.trace_mul_comm,h]; simp [J]
  simp only [ofReal_sum,colC,ofReal_add,ofReal_natCast,ofReal_one]
  rw [← e]
  simp [column,Matrix.trace,Matrix.mul_apply]

lemma lower (hm : 1≤ m) (X : Matrix (J m) (Fin n) ℂ) (h : X*Xᴴ = 1) :
    fac m * ((m:ℝ)+1)^2 ≤
      (n:ℝ) * ∑ i, ∑ j, normSq ((Xᴴ*B m i*X) j j) := by
  have p : 0≤fac m := by
    unfold fac
    rw [sub_nonneg,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show (1:ℝ)≤ m by exact_mod_cast hm]
  have t := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℝ)) (fun j => colN (column X j))
  simp only [one_mul,power X h,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at t
  rw [sum_comm (s:=univ) (t:=univ)]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left t p
    _ = (n:ℝ)*∑ j, fac m * colN (column X j)^2 := by rw [← mul_sum]; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity)
      intro j _
      simp_rw [entry_col X j]
      rw [formula hm]
      exact le_add_of_nonneg_right (div_nonneg (normSq_nonneg _) (by norm_num))
end
end QSymm

namespace QSymm
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1850000
set_option backward.isDefEq.respectTransparency false
variable {m n : ℕ}

def slot (h : m+1 ≤ n) : Matrix (Fin n) (J m) ℂ :=
  Matrix.of fun i j => if i = Fin.castLE h j then 1 else 0
lemma iso (h : m+1 ≤ n) : (slot h)ᴴ * slot h = 1 := by
  ext i j
  simp [slot,Matrix.mul_apply,Matrix.one_apply,ite_mul,apply_ite conj,eq_comm]

def fam (e : Fin (n-1) ≃ Idx m) (T : Matrix (Fin n) (J m) ℂ) :=
  fun i => T * B m (e i) * Tᴴ
lemma herm (e : Fin (n-1) ≃ Idx m) (T : Matrix (Fin n) (J m) ℂ) (i : Fin (n-1)) :
    (fam e T i).IsHermitian := by
  change (fam e T i)ᴴ = _
  simp [fam, (hermB _).eq, Matrix.mul_assoc]

lemma comp (T : Matrix (Fin n) (J m) ℂ) (h : Tᴴ*T=1) (B C : Mat m) :
    T*B*Tᴴ*(T*C*Tᴴ) = T*(B*C)*Tᴴ := by
  calc
    _ = T*B*(Tᴴ*T)*C*Tᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h,Matrix.mul_one,← Matrix.mul_assoc]

lemma tr (T : Matrix (Fin n) (J m) ℂ) (h : Tᴴ*T=1) (B : Mat m) :
    (T*B*Tᴴ).trace=B.trace := by
  rw [Matrix.trace_mul_cycle,h,Matrix.one_mul]

lemma moment (e : Fin (n-1) ≃ Idx m) (T : Matrix (Fin n) (J m) ℂ) (h : Tᴴ*T=1) (hm : 0< m) :
    (∑ i, ∑ j, (fam e T i*fam e T j*fam e T i*fam e T j).trace.re) =
      ((n-1:ℕ):ℝ)*fac m := by
  have v : Fintype.card (Idx m) = n-1 := by rw [← Fintype.card_congr e, Fintype.card_fin]
  simp only [fam,comp T h,tr T h]
  conv_rhs => rw [← v,← momentB hm]
  let f := fun (x y : Idx m) => (B m x * B m y * B m x * B m y).trace.re
  change (∑ i, ∑ j, f (e i) (e j)) = ∑ i, ∑ j, f i j
  simp only [Equiv.sum_comp e]
  exact Equiv.sum_comp e (fun i => ∑ j, f i j)

lemma allU (e : Fin (n-1) ≃ Idx m) (T : Matrix (Fin n) (J m) ℂ) (h : Tᴴ*T=1) (hm : 0< m)
    (U : Matrix (Fin n) (Fin n) ℂ) (hu : Uᴴ * U = 1) :
    fac m * ((m:ℝ)+1)^2 ≤ (n:ℝ)*QFlat.diagMass (QFlat.changeBasis (fam e T) U) := by
  have u := mul_eq_one_comm.mp hu
  have g : Tᴴ*U*(Tᴴ*U)ᴴ = 1 := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc Tᴴ,u,Matrix.mul_one,h]
  have l := lower hm (Tᴴ*U) g
  unfold QFlat.diagMass QFlat.changeBasis fam
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] at l
  simp only [Matrix.mul_assoc]
  rw [Equiv.sum_comp e (fun x => ∑ j, normSq ((Uᴴ * (T * (B m x * (Tᴴ * U)))) j j))]
  exact l

lemma gap {r s : ℝ} (hr : 7≤ r) (hn : r≤ s) (h : 2*s=r*(r+1)) :
    s - (2-1/s + (s-1)*(1/2-1/r)) < (1/2-1/r)*r^2 := by
  have p : 0< r := by linarith
  have q : 0< s := by linarith
  have z : 1/s ≤ 1/r := by gcongr
  have e : (1/2-1/r)*r^2 - (s - (2-1/s + (s-1)*(1/2-1/r))) =
      r*(r-7)/4+1+(1/r-1/s) := by
    field_simp
    <;> linear_combination (-2*(r+2)*s)*h
  linarith only [e,z,mul_nonneg p.le (sub_nonneg.mpr hr)]

lemma ex (r n : ℕ) (hr : 7≤ r) (hn : 2*n=r*(r+1)) :
    ∃ A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ,
    (∀ i, (A i).IsHermitian) ∧ (∀ i, (A i).trace = 0) ∧
    (∀ i j, (A i * A j).trace = if i=j then 1 else 0) ∧
    (∑ i, ∑ j, (A i*A j*A i*A j).trace.re) = ((n:ℝ)-1) * (1/2-1/(r:ℝ)) ∧
    (n:ℝ)-(2-1/(n:ℝ) + ((n:ℝ)-1)*(1/2-1/(r:ℝ))) < (1/2-1/(r:ℝ))*(r:ℝ)^2 ∧
    ∀ U : Matrix (Fin n) (Fin n) ℂ, Uᴴ*U=1 →
      (1/2-1/(r:ℝ))*(r:ℝ)^2 ≤ (n:ℝ) * QFlat.diagMass (QFlat.changeBasis A U) := by
  obtain ⟨m, rfl⟩ : ∃ m, r=m+1 := ⟨r-1, by omega⟩
  have hm : 0< m := by omega
  have l : m+1≤ n := by nlinarith
  have c := count hm
  have eq : Fintype.card (Fin (n-1)) = Fintype.card (Idx m) := by
    rw [Fintype.card_fin]
    rw [show m+1+1=m+2 by omega] at hn
    omega
  let e := Fintype.equivOfCardEq eq
  refine ⟨fam e (slot l), herm _ _, ?_, ?_,?_,?_,?_⟩
  · intro i; rw [fam,tr _ (iso l),trB hm]
  · intro i j; rw [fam,fam,comp _ (iso l),tr _ (iso l),gramB hm]
    simp
  · rw [moment e _ (iso l) hm,fac,Nat.cast_sub (by omega : 1≤ n)]
    push_cast
    rfl
  · exact gap (by exact_mod_cast hr) (by exact_mod_cast l) (by exact_mod_cast hn)
  · intro U hu
    simpa only [fac,Nat.cast_add,Nat.cast_one] using allU e _ (iso l) hm U hu
end
end QSymm

theorem qubit_symmetric_support_fourth_moment_deficit (r n : ℕ) (hr : 7≤ r) (hn : 2*n=r*(r+1)) :
    ∃ A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ,
    (∀ i, (A i).IsHermitian) ∧ (∀ i, (A i).trace = 0) ∧
    (∀ i j, (A i * A j).trace = if i=j then 1 else 0) ∧
    (∑ i, ∑ j, (A i*A j*A i*A j).trace.re) = ((n:ℝ)-1) * (1/2-1/(r:ℝ)) ∧
    (n:ℝ)-(2-1/(n:ℝ) + ((n:ℝ)-1)*(1/2-1/(r:ℝ))) < (1/2-1/(r:ℝ))*(r:ℝ)^2 ∧
    ∀ U : Matrix (Fin n) (Fin n) ℂ, U.conjTranspose*U=1 →
      (1/2-1/(r:ℝ))*(r:ℝ)^2 ≤ (n:ℝ) * QFlat.diagMass (QFlat.changeBasis A U) := by exact QSymm.ex r n hr hn
