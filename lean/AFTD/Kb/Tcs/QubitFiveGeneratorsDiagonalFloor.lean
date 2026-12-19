import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLossStrictNearDiagonal

/-!
# qubit_five_generators_diagonal_floor

Topic: quantum   Node: 5db82ed5ace4

Provenance: original. Related work: OP-3544, inspired by the compression objective in arXiv:2612.14414 equation (3). The known quadratic map to the four-sphere in arXiv:2002.05010 section 3.2 equations (76)–(78) gives the pointwise identity in this calculation. The six-level application tests a proposed commutator bound for diagonal mass. Experiment 67164.

There are five trace-orthonormal traceless Hermitian complex six by six matrices with summed squared diagonal entries equal to 2/3 in the standard basis and at least 2/3 after every common unitary conjugation. The sum over all ordered pairs of the squared Frobenius norms of their commutators is 20.
-/

namespace QFive
open Matrix Finset Complex
open scoped ComplexConjugate
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
noncomputable section

abbrev K := Fin 5
abbrev L := Fin 6
abbrev R := Fin 4
abbrev Mat := Matrix L L ℂ
abbrev Block := Matrix R R ℂ
abbrev V := Matrix R L ℂ
def a : ℂ := (Real.sqrt (1/2):ℂ)
def b : ℂ := (Real.sqrt (1/6):ℂ)
lemma ac : conj a = a := by simp [a]
lemma bc : conj b = b := by simp [b]
lemma aa : a*a = 1/2 := by
  rw [a,← ofReal_mul,Real.mul_self_sqrt (by norm_num)]
  norm_num
lemma bb : b*b = 1/6 := by
  rw [b,← ofReal_mul,Real.mul_self_sqrt (by norm_num)]
  norm_num

def T : Matrix L R ℂ := !![
 a,0,b,0; 0,a,0,b; -a,0,b,0; 0,-a,0,b; 0,0,-2*b,0; 0,0,0,-2*b]
lemma iso : Tᴴ*T=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [T,Matrix.mul_apply,L,Fin.sum_univ_succ,ac,bc,aa,bb,Matrix.one_apply,Fin.ext_iff] <;>
    ring_nf <;> rw [sq,bb] <;> norm_num [map_ofNat]

def mass (X : V) (x : L) := ∑ i, normSq (X i x)
lemma equal (x : L) : mass Tᴴ x = 2/3 := by
  apply Complex.ofReal_injective
  rw [mass,ofReal_sum]
  fin_cases x <;>
    norm_num [normSq_eq_conj_mul_self,T,R,Fin.sum_univ_succ,ac,bc,aa,bb] <;>
    ring_nf <;> rw [sq,bb] <;> norm_num [map_ofNat]
lemma total (X : V) (h : X*Xᴴ=1) : ∑ x, mass X x = 4 := by
  apply Complex.ofReal_injective
  have e : (Xᴴ*X).trace=4 := by rw [Matrix.trace_mul_comm,h]; norm_num [R]
  simpa [mass,ofReal_sum,normSq_eq_conj_mul_self,Matrix.trace, Matrix.mul_apply] using e

def B (W : Block) : Mat := T*W*Tᴴ
lemma bmul (W Z : Block) : (B W * B Z) = B (W*Z) := by
  calc
    _ = T * W * (Tᴴ*T) * Z * Tᴴ := by simp only [B,Matrix.mul_assoc]
    _ = _ := by rw [iso,Matrix.mul_one]; simp only [B, Matrix.mul_assoc]
lemma bh (W : Block) : (B W)ᴴ = B Wᴴ := by simp [B,Matrix.mul_assoc]
lemma tr (W : Block) : (B W).trace = W.trace := by
  rw [B,Matrix.trace_mul_cycle,iso,Matrix.one_mul]
end
end QFive

namespace QFive
open Matrix Finset Complex
open scoped ComplexConjugate
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
noncomputable section
def G : K → Block := ![
 !![0,0,1,0;0,0,0,1;1,0,0,0;0,1,0,0],
 !![0,0,I,0;0,0,0,I;-I,0,0,0;0,-I,0,0],
 !![0,1,0,0;1,0,0,0;0,0,0,-1;0,0,-1,0],
 !![0,I,0,0;-I,0,0,0;0,0,0,-I;0,0,I,0],
 !![1,0,0,0;0,-1,0,0;0,0,-1,0;0,0,0,1]]
def P (i : K) := ((1:ℂ)/2) • G i
def A (i : K) := B (P i)
lemma gp (i : K) : (P i)ᴴ = P i := by
  have h : (G i)ᴴ = G i := by
    ext j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [G]
  simp [P,h]
lemma herm (i : K) : (A i).IsHermitian := by
  change (A i)ᴴ = A i
  rw [A,bh,gp]
lemma trA (i : K) : (A i).trace = 0 := by
  rw [A,tr,P,Matrix.trace_smul]
  fin_cases i <;> norm_num [G,Matrix.trace,R,Fin.sum_univ_succ]

lemma gram (i j : K) : (A i*A j).trace = if i=j then 1 else 0 := by
  rw [A,A,bmul,tr,P,P,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul]
  fin_cases i <;> fin_cases j <;>
    norm_num [G,Matrix.trace,R,Matrix.mul_apply,Fin.sum_univ_succ,Fin.ext_iff]

lemma psq (i : K) : P i*P i=((1:ℂ)/4) • (1:Block) := by
  rw [P,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have p : G i*G i=1 := by
    ext j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [G,R,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,Fin.ext_iff]
  rw [p]
  norm_num

lemma alt (i j : K) : ((P i * P j)*(P i * P j)).trace =
    if i=j then 1/4 else -1/4 := by
  rw [P,P]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,Matrix.trace_smul,smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [G,Matrix.trace,R,Matrix.mul_apply,Fin.sum_univ_succ,Fin.ext_iff]

lemma swap (i j : K) : ((P i*P j)*(P j*P i)).trace = 1/4 := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (P j),psq,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,psq,smul_smul,Matrix.trace_smul]
  norm_num [R]

def cost (U V : Mat) := ((U*V - V*U)ᴴ * (U*V - V*U)).trace.re
lemma cost_pair (i j : K) : cost (A i) (A j) = if i=j then 0 else 1 := by
  rw [cost,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,(herm i).eq,(herm j).eq]
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub]
  simp only [A,bmul,Matrix.trace_sub,tr,swap,alt]
  by_cases h : i=j
  · subst j; norm_num
  · norm_num [h, Ne.symm h]
lemma comm : ∑ i, ∑ j, cost (A i) (A j) = 20 := by
  have p (i j : K) : cost (A i) (A j) = 1 - (if i=j then 1 else 0) := by
    rw [cost_pair]; split <;> norm_num
  simp_rw [p]
  norm_num [sum_sub_distrib,K]
end
end QFive

namespace QFive
open Matrix Finset Complex
open scoped ComplexConjugate
set_option maxHeartbeats 2800000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
noncomputable section
lemma sphere (X : V) (x : L) :
    ∑ j, normSq ((Xᴴ * P j * X) x x) = (mass X x)^2/4 := by
  apply Complex.ofReal_injective
  have h (j : K) : conj ((Xᴴ * P j * X) x x) = (Xᴴ * P j * X) x x := by
    have w : (Xᴴ * P j * X)ᴴ = Xᴴ * P j * X := by simp [gp,Matrix.mul_assoc]
    exact congrFun (congrFun w x) x
  simp only [mass,ofReal_sum,ofReal_div,ofReal_pow,ofReal_ofNat,normSq_eq_conj_mul_self,h,← sq]
  simp only [P,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]
  have five (f : K → ℂ) : ∑ j, f j = f 0 + (f 1 + f 2 + f 3 + f 4) := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_four]; rfl
  simp only [five,G,Matrix.mul_apply,R,Fin.sum_univ_four,Matrix.of_apply,Matrix.cons_val]
  norm_num
  ring_nf
  <;> norm_num [I_sq]
  <;> ring

lemma allD (U : Mat) : QFlat.diagMass (n:=6) (QFlat.changeBasis A U) =
    ∑ x, (mass (Tᴴ*U) x)^2/4 := by
  rw [QFlat.diagMass,sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sphere]
  simp only [A,B,QFlat.changeBasis,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
lemma di : QFlat.diagMass (n:=6) A = 2/3 := by
  have h := allD 1
  have p : QFlat.changeBasis (n:=6) A 1 = A := by funext; simp [QFlat.changeBasis]
  rw [p] at h
  norm_num [equal,L] at h
  exact h
lemma low (U : Mat) (hu : Uᴴ*U=1) :
    QFlat.diagMass (n:=6) A ≤ QFlat.diagMass (n:=6) (QFlat.changeBasis A U) := by
  have h : Tᴴ * U * (Tᴴ * U)ᴴ = 1 := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,Matrix.mul_assoc Tᴴ,
      mul_eq_one_comm.mp hu,Matrix.mul_one,iso]
  have t := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : L => (1:ℝ)) (mass (Tᴴ*U))
  simp only [one_mul,total _ h,one_pow,sum_const,card_univ,L,Fintype.card_fin,nsmul_eq_mul,mul_one] at t
  rw [di,allD,← Finset.sum_div]
  norm_num at t
  linarith
end
end QFive

theorem qubit_five_generators_diagonal_floor :
    ∃ A : Fin 5 → Matrix (Fin 6) (Fin 6) ℂ,
    (∀ i, (A i).IsHermitian) ∧ (∀ i, (A i).trace = 0) ∧
    (∀ i j, (A i * A j).trace = if i=j then 1 else 0) ∧
    QFlat.diagMass (n:=6) A = 2/3 ∧
    (∀ U : Matrix (Fin 6) (Fin 6) ℂ, U.conjTranspose*U=1 →
      QFlat.diagMass (n:=6) A ≤ QFlat.diagMass (n:=6) (QFlat.changeBasis A U)) ∧
    (∑ i, ∑ j, ((A i * A j - A j * A i).conjTranspose * (A i * A j - A j * A i)).trace.re) = 20 := by exact ⟨QFive.A,QFive.herm,QFive.trA,QFive.gram,QFive.di,QFive.low,QFive.comm⟩
