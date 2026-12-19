import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCommutatorEnergySharpCoordinateObstruction
import AFTD.Kb.Tcs.QubitSymmetricTracelessMomentMap
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# qubit_balanced_squares_no_hollow_frame

Topic: quantum   Node: 71002f7d9de2

Provenance: original. Related work: OP-3544, IN-2286. Tests a possible reduction from scalar sum of squares to simultaneous hollowization for the compression objective in arXiv:2612.14414, equation (3). Compare arXiv:2601.21801, Theorem 1 on hollowization by measurement frames and arXiv:1210.6625, Theorem 3.5 on trace vectors for unital star subalgebras. The observables here are an orthonormal family, with no algebra hypothesis. Experiments 69084, 69085 and 69099.

For each natural m>0 there exists a family A indexed by (Fin (m+1) × Fin 3) ⊕ Fin m of complex square matrices on Fin 2 × Fin (m+1) × Fin 2. Every A i is Hermitian and has trace zero, trace(A i * A j) is 1 for i=j and 0 otherwise, and the sum over i of A i * A i equals (4m+3)/(4(m+1)) times the identity. For every natural number t and every complex matrix U with these same row indices and column indices Fin t satisfying U * Uᴴ = I, there are an index i and a column x such that the (x,x) entry of Uᴴ * A i * U is nonzero.
-/

namespace QBal
open Matrix Finset Complex
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {m : ℕ}

abbrev K (m : ℕ) := Fin (m+1)
abbrev S (m : ℕ) := K m × Fin 2
abbrev L (m : ℕ) := Fin 2 × S m
abbrev O (m : ℕ) := (K m × Fin 3) ⊕ Fin m
abbrev Z := Matrix (Fin 2) (Fin 2) ℂ
abbrev M (m : ℕ) := Matrix (L m) (L m) ℂ
def a (m : ℕ) : ℝ := Real.sqrt ((4*m+3)/(6*(m+1:ℝ)))
def b (m : ℕ) : ℝ := Real.sqrt ((2*m+3)/(6*(m+1:ℝ)))

lemma aa (m : ℕ) : (a m:ℂ) * (a m:ℂ) = (4*m+3)/(6*(m+1:ℂ)) := by
  rw [a,← ofReal_mul,Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl
lemma bb (m : ℕ) : (b m:ℂ) * (b m:ℂ) = (2*m+3)/(6*(m+1:ℂ)) := by
  rw [b,← ofReal_mul,Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl
lemma bigger (hm : 0 < m) : b m < a m :=
  Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right (by
    have t : 0 < (m:ℝ) := by exact_mod_cast hm
    linarith) (by positivity))
lemma denom (m : ℕ) : (m:ℂ)+1≠0 := by exact_mod_cast (show m+1≠0 by omega)
lemma both (m : ℕ) : (a m:ℂ) * (a m:ℂ) + (b m:ℂ) * (b m:ℂ) = 1 := by
  have p := denom m
  rw [aa,bb]; field_simp; ring

def coeff (m : ℕ) : Fin 2 → ℂ := ![(a m:ℂ),(b m:ℂ)]
def spin (i : K m) (u : Fin 3) (p : S m) : Z :=
  if i=p.1 then coeff m p.2 • QSharp.P u else 0
def aux (i : Fin m) (p : S m) : Z :=
  if p.2 = 1 then (QSymm.w * QSymm.d i p.1) • (1:Z) else 0
def data (j : O m) : S m → Z := Sum.elim (fun q => spin q.1 q.2) aux j
def A (j : O m) : M m := blockDiagonal (data j)

lemma herm (j : O m) : (A j).IsHermitian := by
  change (A j)ᴴ = A j
  rw [A,blockDiagonal_conjTranspose]
  congr 1
  funext p
  rcases j with ⟨i,u⟩|i
  · have c : conj (coeff m p.2) = coeff m p.2 := by
      generalize p.2 = t
      fin_cases t <;> simp [coeff]
    simp [data,spin,c,QSharp.starP,apply_ite Matrix.conjTranspose]
  · simp [data,aux,QSymm.realD,QSymm.w,apply_ite Matrix.conjTranspose]

lemma tr (hm : 0 < m) (j : O m) : (A j).trace = 0 := by
  rw [A,trace_blockDiagonal,Fintype.sum_prod_type]
  rcases j with ⟨i,u⟩|i
  · simp [data,spin,apply_ite Matrix.trace,QSharp.trP]
  · simp [data,aux,Fin.sum_univ_two,← sum_mul,← mul_sum,QSymm.sumD hm]

lemma sgram (i j : K m) (u v : Fin 3) :
    (A (Sum.inl (i,u)) * A (Sum.inl (j,v))).trace = if i=j ∧ u=v then 1 else 0 := by
  rw [A,A,← blockDiagonal_mul,trace_blockDiagonal,Fintype.sum_prod_type]
  have e (k : K m) (x : Fin 2) :
      (spin i u (k,x) * spin j v (k,x)).trace =
        if i=k then (if j=k then (if u=v then coeff m x * coeff m x else 0) else 0) else 0 := by
    simp [spin,ite_mul,mul_ite,apply_ite Matrix.trace,Matrix.smul_mul,
      Matrix.mul_smul,QSharp.gp]
    <;> split_ifs <;> simp_all
  simp only [data,Sum.elim_inl,e]
  by_cases h : i=j
  · subst j
    by_cases d : u=v <;> simp [d,Fin.sum_univ_two,coeff,both]
  simp [Fin.sum_univ_two,h,Ne.symm h]

lemma agram (hm : 0 < m) (i j : Fin m) :
    (A (Sum.inr i) * A (Sum.inr j)).trace = if i=j then 1 else 0 := by
  rw [A,A,← blockDiagonal_mul,trace_blockDiagonal,Fintype.sum_prod_type]
  refine Eq.trans ?_ (QSymm.gramD hm i j)
  refine sum_congr rfl fun k _ => ?_
  simp [data,aux,Fin.sum_univ_two,Matrix.smul_mul,Matrix.mul_smul]
  linear_combination 2*QSymm.d i k * QSymm.d j k * QSymm.ww

lemma mixed (i : K m) (u : Fin 3) (j : Fin m) :
    (A (Sum.inl (i,u)) * A (Sum.inr j)).trace = 0 := by
  rw [A,A,← blockDiagonal_mul,trace_blockDiagonal,Fintype.sum_prod_type]
  simp [data,spin,aux,Fin.sum_univ_two,ite_mul,apply_ite Matrix.trace,Matrix.smul_mul,
    Matrix.mul_smul,QSharp.trP]

lemma gram (hm : 0 < m) (i j : O m) :
    (A i * A j).trace = if i=j then 1 else 0 := by
  rcases i with ⟨i,u⟩|i <;> rcases j with ⟨j,v⟩|j
  · simp [sgram]
  · simp [mixed]
  · rw [Matrix.trace_mul_comm]
    simp [mixed]
  · simp [agram hm]

end
end QBal

namespace QBal
open Matrix Finset Complex
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {m : ℕ}

lemma squareP (u : Fin 3) : QSharp.P u * QSharp.P u = ((1:ℂ)/2) • (1:Z) := by
  rw [QSharp.P,Matrix.smul_mul,Matrix.mul_smul,smul_smul,QSharp.cc]
  congr 1
  ext i j
  fin_cases u <;> fin_cases i <;> fin_cases j <;>
    norm_num [QSharp.W,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

def factor (m : ℕ) := (4*(m:ℂ)+3)/(4*((m:ℂ)+1))

lemma squares (hm : 0 < m) (k : K m) (x : Fin 2) :
    (∑ j : O m,data j (k,x) * data j (k,x)) = factor m • (1:Z) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  have t (i : K m) (u : Fin 3) : spin i u (k,x) * spin i u (k,x) =
      if i=k then (coeff m x * coeff m x / 2) • (1:Z) else 0 := by
    by_cases h : i=k
    · simp only [spin,h,if_true,Matrix.smul_mul,Matrix.mul_smul,squareP,smul_smul]
      congr 1
      ring
    · simp [spin,h]
  have l : (∑ i : K m, ∑ u : Fin 3, spin i u (k,x) * spin i u (k,x)) =
      (3 * (coeff m x * coeff m x) / 2) • (1:Z) := by
    rw [sum_comm]
    have z (v : Z) : (∑ i : K m,if i=k then v else 0) = v := by simp
    simp only [t,z,sum_const,card_univ,Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
    apply congrArg (fun s : ℂ => s • (1:Z))
    push_cast
    ring
  simp only [data,Sum.elim_inl,Sum.elim_inr,l]
  have den := denom m
  fin_cases x
  · simp [aux,coeff,aa]
    unfold factor
    field_simp
    <;> ring
  · have g (j : Fin m) : aux j (k,1) * aux j (k,1) =
        (QSymm.d j k * QSymm.d j k / 2) • (1:Z) := by
      simp only [aux,if_true,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul]
      congr 1
      linear_combination QSymm.d j k * QSymm.d j k * QSymm.ww
    change (3 * ((b m:ℂ) * (b m:ℂ)) / 2) • (1:Z) +
      (∑ j : Fin m,aux j (k,1) * aux j (k,1)) = _
    simp only [g,← Finset.sum_smul,← Finset.sum_div,QSymm.kernelD hm,QSymm.kd,
      if_true,bb,← add_smul]
    congr 1
    unfold factor
    field_simp
    <;> ring

lemma balance (hm : 0 < m) : (∑ j : O m,A j * A j) = factor m • (1:M m) := by
  ext ⟨i,k,x⟩ ⟨j,l,y⟩
  simp only [A,← blockDiagonal_mul,Matrix.sum_apply,blockDiagonal_apply']
  by_cases e : (k,x)=(l,y)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    simp only [if_true,← Matrix.sum_apply,squares hm,Matrix.smul_apply,Matrix.one_apply]
    simp
  · simp [e,Matrix.one_apply,show (i,k,x)≠(j,l,y) from fun h => e (Prod.mk.inj h).2]

end
end QBal

namespace QBal
open Matrix Finset Complex
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {m : ℕ}

variable {T : Type} [Fintype T]
def mass (X : Matrix (Fin 2) T ℂ) (x : T) := normSq (X 0 x) + normSq (X 1 x)

lemma spin_id (X : Matrix (Fin 2) T ℂ) (x : T) :
    ∑ j, normSq ((Xᴴ * QSharp.P j * X) x x) = (mass X x)^2/2 := by
  have p (j : Fin 3) : normSq ((Xᴴ * QSharp.P j * X) x x) =
      1/2 * normSq ((Xᴴ * QSharp.W j * X) x x) := by
    rw [QSharp.P,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,map_mul,QSharp.nc]
  simp only [p]
  norm_num [QSharp.W,Matrix.mul_apply,QSharp.J,QSharp.R,Fin.sum_univ_succ]
  simp only [mass,normSq_apply,mul_re,mul_im,add_re,add_im,neg_re,neg_im,I_re,I_im,conj_re,conj_im]
  ring

def part (U : Matrix (L m) T ℂ) (p : S m) : Matrix (Fin 2) T ℂ := Matrix.of fun i x => U (i,p) x
lemma total (U : Matrix (L m) T ℂ) (h : U*Uᴴ=1) (p : S m) :
    (∑ x,mass (part U p) x) = 2 := by
  have g (i : Fin 2) : (∑ x,normSq (part U p i x)) = 1 := by
    apply Complex.ofReal_injective
    have t := congrFun (congrFun h (i,p)) (i,p)
    simpa [part,ofReal_sum,normSq_eq_conj_mul_self,Matrix.mul_apply,mul_comm] using t
  rw [show ∑ x,mass (part U p) x = _ from sum_add_distrib,g,g]
  norm_num

lemma split (U : Matrix (L m) T ℂ) (B : S m → Z) (x : T) :
    (Uᴴ * blockDiagonal B * U) x x =
    ∑ p, ((part U p)ᴴ * B p * part U p) x x := by
  rw [Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  simp [part,Matrix.mul_apply,Fintype.sum_prod_type,blockDiagonal_apply',ite_mul]

lemma diag (U : Matrix (L m) T ℂ) (i : K m) (u : Fin 3) (x : T) :
    (Uᴴ * A (Sum.inl (i,u)) * U) x x =
      (a m:ℂ) * ((part U (i,0))ᴴ * QSharp.P u * part U (i,0)) x x +
      (b m:ℂ) * ((part U (i,1))ᴴ * QSharp.P u * part U (i,1)) x x := by
  rw [A,split,Fintype.sum_prod_type,sum_eq_single i]
  · simp [data,spin,coeff,Fin.sum_univ_two,Matrix.mul_smul,Matrix.smul_mul]
  · intro j _ e
    simp [data,spin,e.symm]
  · simp

lemma force (X Y : Matrix (Fin 2) T ℂ) (x : T)
    (h : ∀ u, (a m:ℂ) * (Xᴴ * QSharp.P u * X) x x +
      (b m:ℂ) * (Yᴴ * QSharp.P u * Y) x x = 0) :
    a m * mass X x = b m * mass Y x := by
  have f (u : Fin 3) :
      (a m * a m) * normSq ((Xᴴ * QSharp.P u * X) x x) =
      (b m * b m) * normSq ((Yᴴ * QSharp.P u * Y) x x) := by
    have t := congrArg normSq (eq_neg_of_add_eq_zero_left (h u))
    simpa only [normSq_neg,map_mul,normSq_ofReal] using t
  have t := sum_congr (s₁:=univ) rfl (fun u _ => f u)
  rw [← mul_sum,← mul_sum,spin_id,spin_id] at t
  have p : 0 ≤ a m * mass X x := by
    exact mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (normSq_nonneg _) (normSq_nonneg _))
  have q : 0 ≤ b m * mass Y x := by
    exact mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (normSq_nonneg _) (normSq_nonneg _))
  apply (sq_eq_sq₀ p q).mp
  nlinarith only [t]

lemma obstruction (hm : 0 < m) (U : Matrix (L m) T ℂ) (hu : U*Uᴴ=1) :
    ∃ (j : O m) (x : T),(Uᴴ * A j * U) x x ≠ 0 := by
  by_contra! e
  have f (x : T) : a m * mass (part U (0,0)) x = b m * mass (part U (0,1)) x := by
    apply force
    intro u
    rw [← diag,e]
  have t := sum_congr (s₁:=univ) rfl (fun x _ => f x)
  rw [← mul_sum,← mul_sum,total U hu,total U hu] at t
  linarith [bigger hm]

end
end QBal

open Matrix in
theorem qubit_balanced_squares_no_hollow_frame (m : ℕ) (hm : 0 < m) :
    ∃ A : ((Fin (m+1) × Fin 3) ⊕ Fin m) →
      Matrix (Fin 2 × Fin (m+1) × Fin 2) (Fin 2 × Fin (m+1) × Fin 2) ℂ,
      (∀ i, (A i).IsHermitian) ∧
      (∀ i, (A i).trace = 0) ∧
      (∀ i j, (A i * A j).trace = if i=j then 1 else 0) ∧
      (∑ i, A i * A i) = ((4*(m:ℂ)+3)/(4*((m:ℂ)+1))) • 1 ∧
      ∀ (t : ℕ) (U : Matrix (Fin 2 × Fin (m+1) × Fin 2) (Fin t) ℂ), U * Uᴴ = 1 →
        ∃ i x, (Uᴴ * A i * U) x x ≠ 0 := by
  exact ⟨QBal.A,QBal.herm,QBal.tr hm,QBal.gram hm,QBal.balance hm,
    fun _ U h => QBal.obstruction hm U h⟩
