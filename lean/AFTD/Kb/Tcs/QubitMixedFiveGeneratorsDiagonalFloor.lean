import AFTD.Prelude
import AFTD.Kb.Tcs.QubitFiveGeneratorsDiagonalFloor
import AFTD.Kb.Tcs.QubitCompressionLossStrictNearDiagonal
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V

/-!
# qubit_mixed_five_generators_diagonal_floor

Topic: quantum   Node: d4a1628f33b7

Provenance: original. Related work: OP-3544, testing the diagonal-mass approach to the compression objective of arXiv:2612.14414 Eq. (3). Uses the quadratic map in arXiv:2002.05010 §3.2 via qubit_five_generators_diagonal_floor. Experiments 72190 and 72193.

There exist 55 trace-orthonormal traceless Hermitian matrices of size 56 such that 56 times the sum of squared absolute diagonal entries in every common unitary basis is at least 40+4/17, while the sum of squared Frobenius norms of commutators over all ordered pairs is 200+20/81.
-/

namespace QMix
open Matrix Finset Complex
open QFive (K R Block P)
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
abbrev H := K × Bool
abbrev J := H ⊕ Fin 4
abbrev Label := (H × K) ⊕ K
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Chart (n : ℕ) := Fin n ≃ R × J
variable {n : ℕ} (e : Chart n)

def E (j : J) : Matrix (Fin n) R ℂ :=
  Matrix.of fun a i => if a=e.symm (i,j) then 1 else 0
lemma iso (j k : J) : (E e j)ᴴ * E e k = if j=k then 1 else 0 := by
  ext a b
  by_cases p : j=k
  · subst k
    simp [Matrix.mul_apply,E,Matrix.one_apply,ite_mul,eq_comm]
  simp [Matrix.mul_apply,E,Matrix.one_apply,ite_mul,p,Ne.symm p]

def D (j : J) (X : Block) : Sq n := E e j * X * (E e j)ᴴ
lemma dm (j k : J) (X Y : Block) :
    D e j X * D e k Y = if j=k then D e j (X*Y) else 0 := by
  calc
    _ = E e j * X * ((E e j)ᴴ * E e k) * Y * (E e k)ᴴ := by simp only [D,Matrix.mul_assoc]
    _ = _ := by rw [iso]; split_ifs with p <;> simp [D,p,Matrix.mul_assoc]
lemma dh (j : J) (X : Block) : (D e j X)ᴴ = D e j Xᴴ := by
  simp [D,Matrix.mul_assoc]
lemma dt (j : J) (X : Block) : (D e j X).trace = X.trace := by
  rw [D,Matrix.trace_mul_cycle,iso,if_pos rfl,Matrix.one_mul]
lemma ds (j : J) (X Y : Block) : D e j X - D e j Y = D e j (X-Y) := by
  simp [D,Matrix.mul_sub,Matrix.sub_mul]

lemma pt (i : K) : (P i).trace=0 := by
  simpa only [QFive.A,QFive.tr] using QFive.trA i
lemma pg (i j : K) : (P i * P j).trace = if i=j then 1 else 0 := by
  simpa only [QFive.A,QFive.bmul,QFive.tr] using QFive.gram i j
lemma pc (i j : K) :
    (((P i*P j-P j*P i)ᴴ)*(P i*P j-P j*P i)).trace.re = if i=j then 0 else 1 := by
  have h := QFive.cost_pair i j
  rw [QFive.cost,QFive.A,QFive.A,QFive.bmul,QFive.bmul] at h
  have eq (X Y : Block) : QFive.B X - QFive.B Y = QFive.B (X-Y) := by
    simp [QFive.B,Matrix.mul_sub,Matrix.sub_mul]
  rw [eq,QFive.bh,QFive.bmul,QFive.tr] at h
  exact h

@[simp] lemma cross (i : H) (j : Fin 4) : (Sum.inl i : J) ≠ Sum.inr j := by simp
@[simp] lemma cross' (i : H) (j : Fin 4) : (Sum.inr j : J) ≠ Sum.inl i := by simp

def F (i : H × K) := D e (.inl i.1) (P i.2)
def Z (j : K) := D e (.inr 0) (P j) + D e (.inl (j,true)) 1 - D e (.inl (j,false)) 1
def M (j : K) := ((1:ℂ)/3) • Z e j
def A : Label → Sq n := Sum.elim (F e) (M e)

lemma ah (i : Label) : (A e i).IsHermitian := by
  change (A e i)ᴴ = _
  cases i <;> simp [A,F,M,Z,dh,QFive.gp]

lemma atz (i : Label) : (A e i).trace = 0 := by
  cases i <;> simp [A,F,M,Z,Matrix.trace_smul,dt,pt]

lemma fz (i : H × K) (j : K) : (F e i * Z e j).trace=0 := by
  simp only [F,Z,Matrix.mul_add,Matrix.mul_sub,dm]
  split_ifs <;> simp_all [dt,pt]

lemma gz (i j : K) : (Z e i * Z e j).trace = if i=j then 9 else 0 := by
  by_cases p : i=j
  · subst j
    norm_num [Z,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,dm,dt,pg,R]
  norm_num [Z,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,dm,dt,pg,R,p]

lemma agr (i j : Label) : (A e i * A e j).trace = if i=j then 1 else 0 := by
  rcases i with i | i <;> rcases j with j | j
  · simp only [A,F,Sum.elim_inl,dm,Sum.inl.injEq]
    split_ifs with p q <;> simp_all [dt,pg,Prod.ext_iff]
  · simp [A,M,Matrix.mul_smul,Matrix.trace_smul,fz]
  · rw [Matrix.trace_mul_comm]
    simp [A,M,Matrix.mul_smul,Matrix.trace_smul,fz]
  · simp only [A,Sum.elim_inr,M,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,gz,
      Sum.inr.injEq,smul_eq_mul]
    split <;> norm_num
variable {n : ℕ} (e : Chart n)
def cost (X Y : Sq n) := ((X*Y-Y*X)ᴴ * (X*Y-Y*X)).trace.re

lemma ff (i j : H × K) : cost (F e i) (F e j) =
    if i.1=j.1 then (if i.2=j.2 then 0 else 1) else 0 := by
  rw [cost,F,F,dm,dm]
  by_cases t : i.1=j.1
  · simp only [t,if_true,ds,dh,dm,dt,pc]
  simp [t,Ne.symm t]
lemma co (i j : J) (Y : Block) : D e i 1 * D e j Y = D e j Y * D e i 1 := by
  by_cases t : i=j
  · subst j; simp [dm]
  simp [dm,t,Ne.symm t]

lemma fm (i : H × K) (j : K) : F e i * M e j = M e j * F e i := by
  simp only [F,M,Z,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_add,Matrix.add_mul]
  rw [co,co]
  simp [dm]
lemma mm (i j : K) : M e i * M e j - M e j * M e i =
    ((1:ℂ)/9) • D e (.inr 0) (P i*P j - P j*P i) := by
  have f (k l : K) : Z e k * Z e l =
      D e (.inr 0) (P k * P l) +
      (if k=l then D e (.inl (k,true)) 1 + D e (.inl (k,false)) 1 else 0) := by
    by_cases t : k=l
    · subst l
      simp [Z,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,dm]
      abel
    simp [Z,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,dm,t]
  have w : (1:ℂ)/3 * (1/3) = 1/9 := by norm_num
  simp only [M,Matrix.smul_mul,Matrix.mul_smul,smul_smul,w,f,← smul_sub]
  by_cases t : i=j
  · subst j
    simp [D]
  simp [t,Ne.symm t,ds]
lemma cc (i j : K) : cost (M e i) (M e j) = (if i=j then 0 else 1)/81 := by
  rw [cost,mm,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,dh,dm,if_pos rfl,
    Matrix.trace_smul,Matrix.trace_smul,dt,smul_eq_mul,smul_eq_mul]
  generalize h : P i*P j-P j*P i = X
  have v := pc i j
  rw [h] at v
  norm_num [Complex.mul_re,v]
  split <;> ring

lemma totalC : (∑ i, ∑ j, cost (A e i) (A e j)) = 200+20/81 := by
  have h (i : H × K) (j : K) : cost (F e i) (M e j) = 0 := by simp [cost,fm]
  have g (i : K) (j : H × K) : cost (M e i) (F e j) = 0 := by simp [cost,fm]
  have d (i : K) : (∑ j:K, if i=j then (0:ℝ) else 1) = 4 := by
    rw [show (fun j:K => if i=j then (0:ℝ) else 1) =
        fun j => 1-(if i=j then 1 else 0) by funext j; split <;> norm_num]
    norm_num [sum_sub_distrib,QFive.K]
  simp only [Label,Fintype.sum_sum_type,A,Sum.elim_inl,Sum.elim_inr,h,g,cc,ff,sum_const_zero,
    add_zero,zero_add,← Finset.sum_div,d]
  have l (i : H × K) :
      (∑ j : H × K, if i.1=j.1 then (if i.2=j.2 then (0:ℝ) else 1) else 0) = 4 := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.ite_sum_zero, d]
    simp
  simp only [l]
  norm_num [H,QFive.K]
def val {n : ℕ} (U B : Sq n) (x : Fin n) := (Uᴴ * B * U) x x
def mass (U : Sq n) (a : J) (x : Fin n) :=
    ∑ i, normSq (((E e a)ᴴ * U) i x)

lemma vblock (U : Sq n) (a : J) (X : Block) (x : Fin n) :
    val U (D e a X) x =
    (((E e a)ᴴ * U)ᴴ * X * ((E e a)ᴴ * U)) x x := by
  simp [val,D,Matrix.mul_assoc]

lemma vscalar (U : Sq n) (a : J) (x : Fin n) :
    val U (D e a 1) x = (mass e U a x : ℂ) := by
  rw [vblock,Matrix.mul_one]
  simp only [mass,ofReal_sum,normSq_eq_conj_mul_self,Matrix.mul_apply,conjTranspose_apply,
    starRingEnd_apply]

lemma vtotal (U : Sq n) (hu : Uᴴ*U=1) (a : J) : ∑ x, mass e U a x=4 := by
  apply Complex.ofReal_injective
  rw [ofReal_sum]
  simp_rw [← vscalar]
  change (Uᴴ * D e a 1 * U).trace = _
  rw [Matrix.trace_mul_cycle,mul_eq_one_comm.mp hu,Matrix.one_mul,dt]
  norm_num [QFive.R]

lemma sphere (U : Sq n) (a : J) (x : Fin n) :
    ∑ i, normSq (val U (D e a (P i)) x) = (mass e U a x)^2/4 := by
  let X := (E e a)ᴴ * U
  let Y : QFive.V := Matrix.of fun i _ => X i x
  have v (i : K) : val U (D e a (P i)) x = (Yᴴ * P i * Y) 0 0 := by
    rw [vblock]
    change (Xᴴ * P i * X) x x = _
    simp only [Matrix.mul_apply,conjTranspose_apply,Y,Matrix.of_apply]
  simp_rw [v]
  exact QFive.sphere Y 0

lemma mixed (U : Sq n) (i : K) (x : Fin n) :
    val U (M e i) x = (val U (D e (.inr 0) (P i)) x +
      (mass e U (.inl (i,true)) x : ℂ) - (mass e U (.inl (i,false)) x : ℂ))/3 := by
  rw [← vscalar,← vscalar]
  simp only [val,M,Z,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.add_apply,Matrix.sub_apply]
  ring

lemma payment (a b : ℝ) (z : ℂ) :
    (a+b)^2/8 + normSq z/17 ≤
      (a^2/4+b^2/4)+normSq ((z+(a:ℂ)-(b:ℂ))/3) := by
  rw [normSq_div]
  norm_num [normSq_apply]
  nlinarith only [sq_nonneg (17*(a-b)+8*z.re), sq_nonneg z.im]

lemma column (U : Sq n) (x : Fin n) :
    (∑ i : K, (mass e U (.inl (i,true)) x+mass e U (.inl (i,false)) x)^2/8)
      + (mass e U (.inr 0) x)^2/68 ≤ ∑ l, normSq (val U (A e l) x) := by
  have h : (mass e U (.inr 0) x)^2/68 =
      (∑ i, normSq (val U (D e (.inr 0) (P i)) x))/17 := by rw [sphere]; ring
  rw [h,Finset.sum_div,← sum_add_distrib,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [A,Sum.elim_inl,Sum.elim_inr,F,sphere]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [mixed]; exact payment _ _ _

lemma jensen {m : ℕ} (f : Fin m → ℝ) : (∑ i, f i)^2 ≤ m*∑ i, (f i)^2 := by
  simpa using (Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin m => (1:ℝ)) f)

lemma lower (U : Sq n) (hu : Uᴴ * U = 1) :
    40+4/17 ≤ (n:ℝ) * ∑ x, ∑ l, normSq (val U (A e l) x) := by
  have h := mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun x _ => column e U x))
    (Nat.cast_nonneg (α:=ℝ) n)
  refine le_trans ?_ h
  rw [sum_add_distrib,sum_comm,mul_add,Finset.mul_sum]
  have p (i : K) : (8:ℝ) ≤ n * ∑ x,
      (mass e U (.inl (i,true)) x + mass e U (.inl (i,false)) x)^2/8 := by
    have w := jensen (fun x => mass e U (.inl (i,true)) x + mass e U (.inl (i,false)) x)
    rw [sum_add_distrib,vtotal e U hu,vtotal e U hu] at w
    rw [← Finset.sum_div]
    linarith
  have w := sum_le_sum (s:=univ) (fun i _ => p i)
  rw [sum_const,card_univ,show Fintype.card K=5 by rfl,nsmul_eq_mul] at w
  have t := jensen (mass e U (.inr 0))
  rw [vtotal e U hu] at t
  rw [← Finset.sum_div]
  norm_num at w
  linarith
lemma invariant (U B C : Sq n) (hu : Uᴴ * U=1) :
    cost (Uᴴ * B * U) (Uᴴ * C * U) = cost B C := by
  have eu := mul_eq_one_comm.mp hu
  have m (X Y : Sq n) : Uᴴ * X * U * (Uᴴ * Y * U) = Uᴴ * (X * Y) * U := by
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc U Uᴴ,eu,Matrix.one_mul]
  rw [cost,m,m,← Matrix.sub_mul,← Matrix.mul_sub,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,← Matrix.mul_assoc Uᴴ _ U,m,Matrix.trace_mul_cycle,eu,Matrix.one_mul]
  rfl

lemma construction (e : Chart n) (w : Fin (n-1) ≃ Label) :
    ∃ B : Fin (n-1) → Sq n,
    (∀ i, (B i).IsHermitian) ∧ (∀ i, (B i).trace = 0) ∧
    (∀ i j, (B i * B j).trace = if i=j then 1 else 0) ∧
    (∀ U : Sq n, Uᴴ * U = 1 → 40+4/17 ≤ n * QFlat.diagMass (QFlat.changeBasis B U)) ∧
    (∑ i, ∑ j, cost (B i) (B j)) = 200+20/81 := by
  let B := fun i => A e (w i)
  refine ⟨B, fun i => ah _ _, fun i => atz _ _, fun i j => ?_, ?_, ?_⟩
  · simp only [B,agr,w.injective.eq_iff]
  · intro U hu
    rw [QFlat.diagMass,sum_comm]
    have s (x : Fin n) : ∑ i, normSq (QFlat.changeBasis B U i x x) =
        ∑ l, normSq (val U (A e l) x) :=
      Equiv.sum_comp w (fun l => normSq (val U (A e l) x))
    simp_rw [s]
    exact lower e U hu
  · have t (i : Fin (n-1)) : ∑ j, cost (B i) (B j) =
        ∑ l, cost (A e (w i)) (A e l) :=
      Equiv.sum_comp w (fun l => cost (A e (w i)) (A e l))
    simp_rw [t]
    rw [Equiv.sum_comp w (fun i => ∑ l, cost (A e i) (A e l)), totalC]
end
end QMix

theorem qubit_mixed_five_generators_diagonal_floor :
    ∃ B : Fin (56-1) → Matrix (Fin 56) (Fin 56) ℂ,
    (∀ i, (B i).IsHermitian) ∧ (∀ i, (B i).trace = 0) ∧
    (∀ i j, (B i * B j).trace = if i=j then 1 else 0) ∧
    (∀ U : Matrix (Fin 56) (Fin 56) ℂ, U.conjTranspose * U = 1 →
      40+4/17 ≤ (56:ℝ) * QFlat.diagMass (QFlat.changeBasis B U)) ∧
    (∑ i, ∑ j, ((B i * B j - B j * B i).conjTranspose * (B i * B j - B j * B i)).trace.re) =
      200+20/81 := by
  exact QMix.construction (n:=56)
    (Fintype.equivOfCardEq (by norm_num [QMix.J,QMix.H,QFive.K,QFive.R]))
    (Fintype.equivOfCardEq (by norm_num [QMix.Label,QMix.H,QFive.K]))
