import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLossStrictNearDiagonal
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.V

/-!
# qubit_commutator_energy_sharp_coordinate_obstruction

Topic: quantum   Node: a3fc8898aae4

Provenance: original. Related work: OP-3544, IN-2261 and arXiv:2612.14414 equation (3). This witness gives equality for the proposed commutator bound at a global diagonal minimum, while no coordinate restriction there achieves loss at most 2/n. Experiment 67138.

In dimension 16 there exist 15 trace-orthonormal traceless Hermitian complex matrices A such that the following four conditions all hold. First, the sum D(A) over all fifteen matrices and all sixteen diagonal positions of the squared moduli of their diagonal entries is 5/8. Second, for every complex sixteen by sixteen matrix U satisfying UᴴU = I, the family Bᵢ=Uᴴ Aᵢ U has D(B) at least 5/8. Third, the sum over all ordered pairs i,j including i=j of the squared Frobenius norms of Aᵢ Aⱼ − Aⱼ Aᵢ is 60. Fourth, the following coordinate bound holds. Every pair of distinct coordinates x,y has compression cost at least 9/64, where the cost sums one half the squared modulus of the diagonal difference plus twice the squared modulus of the off-diagonal entry.
-/

namespace QSharp
open Matrix Finset Complex
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

abbrev L := Fin 16
abbrev K := Fin 5
abbrev R := Fin 2
abbrev J := Fin 3
abbrev Mat := Matrix L L ℂ
abbrev Col := Matrix L R ℂ
abbrev Two := Matrix R R ℂ

def row : K → R → L → ℤ := ![
  ![![1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],![1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1]],
  ![![1,1,1,1,-1,-1,-1,-1,1,1,1,1,-1,-1,-1,-1],![1,1,-1,-1,-1,-1,1,1,1,1,-1,-1,-1,-1,1,1]],
  ![![1,1,1,1,1,1,1,1,-1,-1,-1,-1,-1,-1,-1,-1],![1,1,1,1,-1,-1,-1,-1,-1,-1,-1,-1,1,1,1,1]],
  ![![1,-1,-1,1,1,-1,-1,1,1,-1,-1,1,1,-1,-1,1],![1,-1,-1,1,1,-1,-1,1,-1,1,1,-1,-1,1,1,-1]],
  ![![1,1,-1,-1,1,1,-1,-1,1,1,-1,-1,1,1,-1,-1],![1,-1,1,-1,-1,1,-1,1,-1,1,-1,1,1,-1,1,-1]]]

def scalar (f g : L → ℤ) :=
  f 0*g 0 + f 1*g 1 + f 2*g 2 + f 3*g 3 + f 4*g 4 + f 5*g 5 + f 6*g 6 + f 7*g 7 + f 8*g 8 + f 9*g 9 + f 10*g 10 + f 11*g 11 + f 12*g 12 + f 13*g 13 + f 14*g 14 + f 15*g 15

def bit (i : K) (x : L) : ℤ := row i 0 x * row i 1 x
def overlap (x y : L) : ℤ := bit 0 x * bit 0 y + bit 1 x * bit 1 y + bit 2 x * bit 2 y +
    bit 3 x * bit 3 y + bit 4 x * bit 4 y
lemma orth : ∀ (i j : K) (a b : R), scalar (row i a) (row j b) =
    if i=j ∧ a=b then 16 else 0 := by decide +kernel
lemma signs : ∀ (i : K) (a : R) (x : L), row i a x = 1 ∨ row i a x = -1 := by decide +kernel
lemma apart : ∀ x y : L, x ≠ y → overlap x y ≤ 1 := by decide +kernel

noncomputable section
def T (i : K) : Col := Matrix.of fun x a => (row i a x:ℂ)/4
lemma scalar_eq (f g : L → ℤ) : ∑ x, f x*g x = scalar f g := by
  simp [scalar,L,Fin.sum_univ_succ,add_assoc]
lemma meet (i j : K) : (T i)ᴴ * T j = if i=j then 1 else 0 := by
  ext a b
  let f := fun x => row i a x * row j b x
  have e : ∀ x : L, ((T i)ᴴ a x * T j x b) = ((f x:ℤ):ℂ)/16 := by
    intro x
    simp [T,f]
    ring
  rw [Matrix.mul_apply]
  simp only [e,← Finset.sum_div,← Int.cast_sum]
  rw [show ∑ x, f x = _ from scalar_eq (row i a) (row j b),orth]
  split_ifs <;> simp_all [Matrix.one_apply]
end
end QSharp

namespace QSharp
open Matrix Finset Complex
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
noncomputable section
def W : J → Two := ![!![0,1;1,0], !![0,I;-I,0], !![1,0;0,-1]]
def c : ℂ := (Real.sqrt (1/2) : ℂ)
def P (j : J) := c • W j
def B (i : K) (M : Two) := T i * M * (T i)ᴴ
def e : Fin 15 ≃ K × J := Fintype.equivOfCardEq (by simp [K,J])
def A (k : Fin 15) := B (e k).1 (P (e k).2)
lemma cc : c*c=1/2 := by
  rw [c,← ofReal_mul,Real.mul_self_sqrt (by norm_num)]
  norm_num
lemma nc : normSq c = 1/2 := by
  simp only [c,normSq_ofReal,← sq,Real.sq_sqrt (by norm_num : (0:ℝ)≤1/2)]
lemma starP (i : J) : (P i)ᴴ = P i := by
  have t : (W i)ᴴ = W i := by
    ext j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [W]
  simp [P,t,c]
lemma trP (i : J) : (P i).trace = 0 := by
  fin_cases i <;> simp [P,W,trace,R,Fin.sum_univ_two]
lemma gp (i j : J) : (P i * P j).trace = if i=j then 1 else 0 := by
  rw [P,P,Matrix.smul_mul,Matrix.mul_smul,smul_smul,cc]
  fin_cases i <;> fin_cases j <;> norm_num [W,trace,R,Fin.sum_univ_two,Matrix.mul_apply]
def comm {α : Type} [Fintype α] (X Y : Matrix α α ℂ) := X*Y - Y*X
def cost {α : Type} [Fintype α] (X Y : Matrix α α ℂ) := ((comm X Y)ᴴ * comm X Y).trace.re
lemma cp (i j : J) : cost (P i) (P j) = if i=j then 0 else 2 := by
  have h : comm (P i) (P j) = ((1:ℂ)/2) • comm (W i) (W j) := by
    simp only [comm,P,Matrix.smul_mul,Matrix.mul_smul,smul_smul,cc,smul_sub]
  rw [cost,h]
  fin_cases i <;> fin_cases j <;> norm_num [W,trace,R,Fin.sum_univ_two,Matrix.mul_apply,comm]

lemma byB (i : K) (M : Two) : (B i M)ᴴ = B i Mᴴ := by simp [B,Matrix.mul_assoc]
lemma trB (i : K) (M : Two) : (B i M).trace = M.trace := by
  rw [B,Matrix.trace_mul_cycle,meet,if_pos rfl,Matrix.one_mul]
lemma same (i : K) (M N : Two) : B i M * B i N = B i (M*N) := by
  calc
    _ = T i * M * ((T i)ᴴ * T i) * N * (T i)ᴴ := by simp only [B,Matrix.mul_assoc]
    _ = _ := by rw [meet,if_pos rfl,Matrix.mul_one]; simp only [B,Matrix.mul_assoc]
lemma other {i j : K} (h : i≠j) (M N : Two) : B i M * B j N = 0 := by
  calc
    _ = T i * M * ((T i)ᴴ * T j) * N * (T j)ᴴ := by simp only [B,Matrix.mul_assoc]
    _ = _ := by rw [meet,if_neg h]; simp
lemma herm (i : Fin 15) : (A i).IsHermitian := by
  change (A i)ᴴ = A i
  rw [A,byB,starP]
lemma trA (i : Fin 15) : (A i).trace=0 := by rw [A,trB,trP]
lemma gram (i j : Fin 15) : (A i * A j).trace=if i=j then 1 else 0 := by
  simp only [A,← e.injective.eq_iff, Prod.ext_iff]
  by_cases h : (e i).1 = (e j).1
  · rw [h,same,trB,gp]; simp
  · rw [other h]; simp [h]
lemma cb (i j : K) (u v : J) :
    cost (B i (P u)) (B j (P v)) = if i=j then (if u=v then 0 else 2) else 0 := by
  by_cases h : i=j
  · subst j
    have hc : comm (B i (P u)) (B i (P v)) = B i (comm (P u) (P v)) := by
      rw [comm,same,same]; simp only [B,comm,Matrix.sub_mul,Matrix.mul_sub]
    rw [cost,hc,byB,same,trB,if_pos rfl]
    exact cp u v
  simp [cost,comm,other h,other (Ne.symm h),h]
lemma total : ∑ i, ∑ j, cost (A i) (A j) = 60 := by
  simp only [A,cb]
  let f := fun (x y : K × J) => if x.1=y.1 then (if x.2=y.2 then (0:ℝ) else 2) else 0
  change ∑ i, ∑ j, f (e i) (e j) = _
  rw [show (∑ i, ∑ j, f (e i) (e j)) = ∑ x, ∑ y, f x y by
    simp only [Equiv.sum_comp e]
    exact Equiv.sum_comp e (fun x => ∑ y, f x y)]
  rw [Fintype.sum_prod_type]
  have z (x : J) : ∑ y : J, (if x=y then (0:ℝ) else 2) = 4 := by
    have p (y : J) : (if x=y then (0:ℝ) else 2) = 2 - if x=y then 2 else 0 := by split <;> norm_num
    simp_rw [p]
    norm_num [sum_sub_distrib,J]
  norm_num [f,Fintype.sum_prod_type,z,K,J]
end
end QSharp

namespace QSharp
open Matrix Finset Complex
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
noncomputable section

abbrev V := Matrix R L ℂ
def mass (X : V) (x : L) := normSq (X 0 x) + normSq (X 1 x)
def diagE (X : V) := ∑ j, ∑ x, normSq ((Xᴴ * P j * X) x x)
lemma spin_id (X : V) (x : L) :
    ∑ j, normSq ((Xᴴ * P j * X) x x) = (mass X x)^2/2 := by
  have p (j : J) : normSq ((Xᴴ * P j * X) x x) =
      1/2 * normSq ((Xᴴ * W j * X) x x) := by
    rw [P, Matrix.mul_smul, Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,map_mul,nc]
  simp only [p]
  norm_num [W,Matrix.mul_apply,J,R,Fin.sum_univ_succ]
  simp only [mass,normSq_apply,mul_re,mul_im,add_re,add_im,neg_re,neg_im,I_re,I_im,conj_re,conj_im]
  ring
lemma sumMass (X : V) (h : X*Xᴴ=1) : ∑ x, mass X x = 2 := by
  apply Complex.ofReal_injective
  have g := congrArg Matrix.trace h
  simp [Matrix.trace,R,Fin.sum_univ_two,Matrix.mul_apply,mul_comm] at g
  simpa [mass,Finset.sum_add_distrib,ofReal_sum,normSq_eq_conj_mul_self,mul_comm] using g
lemma lower (X : V) (h : X*Xᴴ=1) : 1/8 ≤ diagE X := by
  rw [diagE,sum_comm]
  simp_rw [spin_id]
  have p : 0 ≤ ∑ x, (mass X x-1/8)^2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sumMass X h,
    sum_const,card_univ,smul_eq_mul] at p
  rw [← Finset.sum_div]
  norm_num [L] at p
  linarith
lemma eq0 (i : K) : diagE (T i)ᴴ = 1/8 := by
  have p (a : R) (x : L) : normSq ((T i)ᴴ a x) = 1/16 := by
    rcases signs i a x with t|t <;> norm_num [T,t]
  rw [diagE,sum_comm]
  simp_rw [spin_id]
  simp only [mass,p]
  norm_num [L]

lemma allD (U : Mat) :
    QFlat.diagMass (n:=16) (QFlat.changeBasis A U) = ∑ i, diagE ((T i)ᴴ * U) := by
  let f (a : K × J) := ∑ x, normSq ((((T a.1)ᴴ * U)ᴴ * P a.2 * ((T a.1)ᴴ * U)) x x)
  have g := Equiv.sum_comp e f
  rw [Fintype.sum_prod_type] at g
  simpa only [QFlat.diagMass,QFlat.changeBasis,A,f,B,diagE,conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc] using g
lemma di : QFlat.diagMass (n:=16) A = 5/8 := by
  have h := allD 1
  have p : QFlat.changeBasis (n:=16) A 1 = A := by funext; simp [QFlat.changeBasis]
  rw [p] at h
  norm_num [eq0,K] at h
  exact h
lemma minD (U : Mat) (hu : Uᴴ*U=1) :
    5/8 ≤ QFlat.diagMass (n:=16) (QFlat.changeBasis A U) := by
  rw [allD]
  have h (i : K) : (T i)ᴴ * U * ((T i)ᴴ * U)ᴴ = 1 := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,Matrix.mul_assoc (T i)ᴴ,
      mul_eq_one_comm.mp hu,Matrix.mul_one,meet,if_pos rfl]
  have g := sum_le_sum (s:=univ) (fun i _ => lower _ (h i))
  norm_num [K] at g
  exact g
end
end QSharp

namespace QSharp
open Matrix Finset Complex
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
noncomputable section

def val (s t u v : ℂ) (j : J) : ℂ :=
  ((s/4)*W j 0 0 + (t/4)*W j 1 0)*(u/4) + ((s/4)*W j 0 1 + (t/4)*W j 1 1)*(v/4)
def pairCost (x y : L) (M : Mat) :=
  normSq (M x x - M y y)/2 + 2*normSq (M x y)
lemma sign_id (s t u v : ℤ)
    (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (hu : u=1 ∨ u= -1) (hv : v=1 ∨ v= -1) :
    ∑ j, (normSq (val s t s t j - val u v u v j)/4 + normSq (val s t u v j)) =
      (2 - ((s*t*(u*v):ℤ):ℝ))/64 := by
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> rcases hu with rfl|rfl <;>
    rcases hv with rfl|rfl <;> norm_num [val,W,J,Fin.sum_univ_succ,normSq_apply]

lemma entry (i : K) (j : J) (x y : L) :
    B i (P j) x y = c * val (row i 0 x) (row i 1 x) (row i 0 y) (row i 1 y) j := by
  rw [B,P,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]
  simp [T, Matrix.mul_apply, R, Fin.sum_univ_two,val]
lemma atPair (x y : L) (i : K) :
    ∑ j, pairCost x y (B i (P j)) = (2 - ((bit i x * bit i y:ℤ):ℝ))/64 := by
  rw [bit,bit,← sign_id _ _ _ _ (signs i 0 x) (signs i 1 x) (signs i 0 y) (signs i 1 y)]
  apply sum_congr rfl
  intro j _
  simp only [pairCost,entry,← mul_sub,map_mul,nc]
  ring
lemma gap (x y : L) (h : x≠y) :
    9/64 ≤ ∑ k, pairCost x y (A k) := by
  let f (ij : K × J) := pairCost x y (B ij.1 (P ij.2))
  change 9/64 ≤ ∑ k, f (e k)
  rw [Equiv.sum_comp, Fintype.sum_prod_type]
  unfold f
  simp_rw [atPair]
  have g : ((overlap x y):ℝ) ≤ 1 := by exact_mod_cast apart x y h
  simp only [overlap,Int.cast_add] at g
  norm_num [K,Fin.sum_univ_succ] at *
  rw [show bit (2:Fin 3).succ.succ = bit 4 from rfl,show bit (2:Fin 4).succ = bit 3 from rfl]
  linarith
end
end QSharp

theorem qubit_commutator_energy_sharp_coordinate_obstruction : ∃ A : Fin 15 → Matrix (Fin 16) (Fin 16) ℂ,
    (∀ i, (A i).IsHermitian) ∧ (∀ i, (A i).trace = 0) ∧
    (∀ i j, (A i * A j).trace = if i=j then 1 else 0) ∧
    QFlat.diagMass (n:=16) A = 5/8 ∧
    (∀ U : Matrix (Fin 16) (Fin 16) ℂ, U.conjTranspose*U=1 →
      5/8 ≤ QFlat.diagMass (n:=16) (QFlat.changeBasis A U)) ∧
    (∑ i, ∑ j, ((A i * A j - A j * A i).conjTranspose * (A i * A j - A j * A i)).trace.re) = 60 ∧
    ∀ x y : Fin 16, x ≠ y → 9/64 ≤ ∑ i, (Complex.normSq (A i x x - A i y y)/2 + 2*Complex.normSq (A i x y)) := by exact ⟨QSharp.A,QSharp.herm,QSharp.trA,QSharp.gram,QSharp.di,QSharp.minD,QSharp.total,QSharp.gap⟩
