import AFTD.Prelude

/-!
# qubit_finite_projector_cubic_rule

Topic: quantum   Node: 9c0129c24d22

Provenance: helper lemma. OP-3544. Part of the conditional second-column argument for qubit_compression_loss_critical_dimension_uniform_gain, using arXiv:2612.14414 Eq. (3).

In every complex dimension n there are nonnegative weights and positive semidefinite matrices indexed by maps from n indices to 48 symbols. They satisfy XAX=tr(AX)X for all matrices A, have trace one at positive weight, and integrate the product of the three trace functionals at arbitrary complex A,B,C to the six trace terms of the third moment. The weights sum to n(n+1)(n+2).
-/

namespace QMoment3
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

abbrev Sample := Fin 4 × Fin 12
def z (a : Sample) : ℂ :=
  I^a.1.val * (if a.2=0 then 2 else if a.2.val≤8 then 1 else 0)
def disk (f : ℂ → ℂ) : ℂ :=
  12*f 0 + 8*(f 1 + f I + f (-1) + f (-I)) +
  (f 2 + f (2*I) + f (-2) + f (-2*I))

lemma table (f : ℂ → ℂ) : ∑ a, f (z a) = disk f := by
  rw [Fintype.sum_prod_type,Fin.sum_univ_four]
  norm_num [z,Fin.sum_univ_succ,I_sq,pow_succ,disk]
  <;> ring

def L (a b t : ℂ) := a+t*b
def residual (a b c d e f t : ℂ) :=
  conj t * L a b t * L c d t * L e f t -
  (b * L c d t * L e f t + L a b t * d * L e f t + L a b t * L c d t * f)
lemma conj2 : conj (2:ℂ) = 2 := by
  rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]
lemma disc0 (a b c d e f : ℂ) :
    ∑ u, residual a b c d e f (z u) = 0 := by
  rw [table (residual a b c d e f)]
  norm_num [disk,residual,L,conj2]
  ring_nf
  <;> norm_num [conj2,I_sq,show I^3= -I by rw [pow_succ,I_sq];ring,
       show I^4=1 by rw [show 4=2*2 by rfl,pow_mul,I_sq];norm_num]
  <;> ring
lemma disc1 (a b c d e f : ℂ) :
    ∑ u, conj (z u)*residual a b c d e f (z u) = 0 := by
  rw [table (fun t => conj t * residual a b c d e f t)]
  norm_num [disk,residual,L,conj2]
  ring_nf
  <;> norm_num [conj2,I_sq,show I^3= -I by rw [pow_succ,I_sq];ring,
       show I^4=1 by rw [show 4=2*2 by rfl,pow_mul,I_sq];norm_num,
       show I^5=I by rw [pow_succ,show 4=2*2 by rfl,pow_mul,I_sq];norm_num]
  <;> ring
lemma disc2 (a b c d e f : ℂ) :
    ∑ u, conj (z u)^2*residual a b c d e f (z u) = 0 := by
  rw [table (fun t => conj t^2 * residual a b c d e f t)]
  norm_num [disk,residual,L,conj2]
  ring_nf
  <;> norm_num [conj2,I_sq,show I^3= -I by rw [pow_succ,I_sq];ring,
       show I^4=1 by rw [show 4=2*2 by rfl,pow_mul,I_sq];norm_num,
       show I^6= -1 by rw [show 6=2*3 by rfl,pow_mul,I_sq];norm_num]
  <;> ring

def cp (a b c d t : ℂ) := L a b t + conj t * L c d t
lemma parts (a b c d e f g h j k : ℂ) :
    (∑ u, conj (z u) * L a b (z u) * cp c d e f (z u) * cp g h j k (z u)) =
    ∑ u, (b * cp c d e f (z u) * cp g h j k (z u) +
       L a b (z u) * (d+conj (z u)*f) * cp g h j k (z u) +
       L a b (z u) * cp c d e f (z u) * (h+conj (z u)*k)) := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  let r := fun t => residual a b c d g h t + conj t*residual a b c d j k t +
    conj t*residual a b e f g h t + conj t^2*residual a b e f j k t
  trans ∑ u, r (z u)
  · refine sum_congr rfl fun u _ => ?_
    unfold r residual cp
    ring
  simp only [r,sum_add_distrib,disc0,disc1,disc2,add_zero]

variable {n : ℕ}
abbrev Obs (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Vec (n : ℕ) := Fin n → ℂ
abbrev Seed (n : ℕ) := Fin n → Sample
def x (p : Seed n) : Vec n := fun i => z (p i)
def q (A : Obs n) (v : Vec n) := star v ⬝ᵥ A *ᵥ v
def grad (A : Obs n) (v : Vec n) (i : Fin n) := (star v ᵥ* A) i
def lift (v : Vec n) (i : Fin n) (t : ℂ) := v + Pi.single i t

lemma star_lift (v : Vec n) (i : Fin n) (t : ℂ) :
    star (lift v i t) = star v + Pi.single i (conj t) := by
  ext k
  by_cases e : k=i
  · subst k; simp [lift]
  simp [lift,Pi.single_eq_of_ne e]

lemma shift_grad (B : Obs n) (v : Vec n) (i : Fin n) (t : ℂ) :
    grad B (lift v i t) i = grad B v i + conj t * B i i := by
  simp [grad,star_lift,Matrix.add_vecMul]

lemma shift_mv (A : Obs n) (v : Vec n) (i : Fin n) (t : ℂ) :
    (A *ᵥ lift v i t) i = L ((A *ᵥ v) i) (A i i) t := by
  change A i ⬝ᵥ (v+Pi.single i t) = _
  rw [dotProduct_add,dotProduct_single,mul_comm (A i i)]
  rfl

lemma shift_q (A : Obs n) (v : Vec n) (i : Fin n) (t : ℂ) :
    q A (lift v i t) =
    cp (q A v) (grad A v i) ((A *ᵥ v) i) (A i i) t := by
  rw [q,star_lift,add_dotProduct,single_dotProduct,shift_mv,Matrix.dotProduct_mulVec]
  change (star v ᵥ* A) ⬝ᵥ (v + Pi.single i t) + _ = _
  rw [dotProduct_add,dotProduct_single,q,Matrix.dotProduct_mulVec]
  simp only [grad,cp,L,mul_comm t]

lemma renew (f : Vec n → ℂ) (i : Fin n)
    (h : ∀ v, v i=0 → ∑ u, f (lift v i (z u)) = 0) :
    ∑ p : Seed n, f (x p) = 0 := by
  rw [← Equiv.sum_comp (Equiv.funSplitAt i Sample).symm (fun p => f (x p)),
      Fintype.sum_prod_type,sum_comm]
  apply sum_eq_zero
  intro w _
  let v : Vec n := fun j => if b : j=i then 0 else z (w ⟨j,b⟩)
  have e (u : Sample) : x ((Equiv.funSplitAt i Sample).symm (u,w)) = lift v i (z u) := by
    ext j
    by_cases d : j=i
    · subst j; simp [x,v,lift,Equiv.funSplitAt,Equiv.piSplitAt]
    simp [x,v,lift,d,Pi.single_eq_of_ne d,Equiv.funSplitAt,Equiv.piSplitAt]
  simp_rw [e]
  exact h v (by simp [v])

def qc (B : Obs n) (b : ℂ) (v : Vec n) := q B v + b

lemma shift_qc (A : Obs n) (a : ℂ) (v : Vec n) (i : Fin n) (t : ℂ) :
    qc A a (lift v i t) =
    cp (qc A a v) (grad A v i) ((A *ᵥ v) i) (A i i) t := by
  simp only [qc,shift_q,cp,L]
  ring

lemma step (A B C : Obs n) (b c : ℂ) (i : Fin n) :
    (∑ p : Seed n, conj (x p i) * (A *ᵥ x p) i * qc B b (x p) * qc C c (x p)) =
    ∑ p : Seed n, (A i i * qc B b (x p) * qc C c (x p) +
        (A *ᵥ x p) i * grad B (x p) i * qc C c (x p) +
        (A *ᵥ x p) i * qc B b (x p) * grad C (x p) i) := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  apply renew (fun v => conj (v i) * (A *ᵥ v) i * qc B b v * qc C c v -
    (A i i * qc B b v * qc C c v + (A *ᵥ v) i * grad B v i * qc C c v +
      (A *ᵥ v) i * qc B b v * grad C v i)) i
  intro v vi
  have d (t : ℂ) : lift v i t i=t := by simp [lift,vi]
  simp only [d,shift_mv,shift_grad,shift_qc,sum_sub_distrib]
  exact sub_eq_zero.mpr (parts _ _ _ _ _ _ _ _ _ _)

lemma contract (A B : Obs n) (v : Vec n) :
    (∑ i, (A *ᵥ v) i * grad B v i) = q (B*A) v := by
  rw [q,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,dotProduct_comm]
  rfl

lemma reduce (A B C : Obs n) (b c : ℂ) :
    (∑ p : Seed n, q A (x p) * qc B b (x p) * qc C c (x p)) =
    A.trace * (∑ p : Seed n, qc B b (x p) * qc C c (x p)) +
    (∑ p : Seed n, q (B*A) (x p) * qc C c (x p)) +
    (∑ p : Seed n, q (C*A) (x p) * qc B b (x p)) := by
  have t := sum_congr (s₁:=univ) rfl (fun i _ => step A B C b c i)
  rw [sum_comm, sum_comm (s:=univ) (t:=univ) (f:=fun i p =>
    A i i * qc B b (x p) * qc C c (x p) +
      (A *ᵥ x p) i * grad B (x p) i * qc C c (x p) +
      (A *ᵥ x p) i * qc B b (x p) * grad C (x p) i)] at t
  have e (v : Vec n) :
      (∑ i, (A *ᵥ v) i * qc B b v * grad C v i) = q (C*A) v * qc B b v := by
    rw [← contract, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have a (v : Vec n) : (∑ i, conj (v i) * (A *ᵥ v) i) = q A v := rfl
  have d : (∑ i, A i i) = A.trace := rfl
  simp only [sum_add_distrib,e,← sum_mul,a,d,contract] at t
  simpa only [mul_assoc,← mul_sum] using t

@[simp] lemma q0 (v : Vec n) : q 0 v = 0 := by simp [q]
@[simp] lemma qc0 (v : Vec n) : qc 0 1 v = 1 := by simp [qc]
@[simp] lemma qc' (A : Obs n) (v : Vec n) : qc A 0 v = q A v := by simp [qc]

lemma first (A : Obs n) :
    (∑ p : Seed n, q A (x p)) = (Fintype.card (Seed n):ℂ) * A.trace := by
  simpa [mul_comm] using reduce A 0 0 1 1
lemma second (A B : Obs n) :
    (∑ p : Seed n, q A (x p) * q B (x p)) =
      (Fintype.card (Seed n):ℂ) * (A.trace * B.trace + (B*A).trace) := by
  have h := reduce A B 0 0 1
  simp only [qc',qc0,mul_one,zero_mul,q0,sum_const_zero,add_zero,first] at h
  rw [h]
  ring
lemma third (A B C : Obs n) :
    (∑ p : Seed n, q A (x p) * q B (x p) * q C (x p)) =
      (Fintype.card (Seed n):ℂ) * (A.trace * B.trace * C.trace +
        A.trace * (C*B).trace + B.trace * (C*A).trace + C.trace * (B*A).trace +
        (C*(B*A)).trace + (B*(C*A)).trace) := by
  have h := reduce A B C 0 0
  simp only [qc',second] at h
  rw [h]
  ring

open scoped ComplexOrder

def out (v : Vec n) := vecMulVec v (star v)
def radius (v : Vec n) := (out v).trace.re
def X (v : Vec n) : Obs n := ((radius v:ℂ)⁻¹) • out v
def mass (v : Vec n) := radius v^3 / (48:ℝ)^n

lemma radius_eq (v : Vec n) : (radius v:ℂ) = (out v).trace := by
  have t := (Complex.nonneg_iff.mp (Matrix.posSemidef_vecMulVec_self_star v).trace_nonneg).2
  exact Complex.ext rfl ((Complex.ofReal_im _).trans t)
lemma rn (v : Vec n) : 0 ≤ radius v :=
  (Complex.nonneg_iff.mp (Matrix.posSemidef_vecMulVec_self_star v).trace_nonneg).1

lemma mass_nn (v : Vec n) : 0 ≤ mass v :=
  div_nonneg (pow_nonneg (rn v) _) (by positivity)

lemma psd (v : Vec n) : (X v).PosSemidef := by
  apply PosSemidef.smul (Matrix.posSemidef_vecMulVec_self_star v)
  rw [← ofReal_inv]
  exact Complex.nonneg_iff.mpr ⟨by rw [ofReal_re]; exact inv_nonneg.mpr (rn v),ofReal_im ((radius v)⁻¹)⟩

lemma trX (v : Vec n) (h : 0 < mass v) : (X v).trace = 1 := by
  have z : radius v ≠ 0 := by intro e; simp [mass,e] at h
  rw [X,trace_smul,smul_eq_mul,← radius_eq,inv_mul_cancel₀ (by exact_mod_cast z)]

lemma rank (v : Vec n) (A : Obs n) : X v * A * X v = (A*X v).trace • X v := by
  have e : out v*A*out v = (A*out v).trace • out v := by
    rw [Matrix.mul_assoc,out,mul_vecMulVec,vecMulVec_mul_vecMulVec,trace_vecMulVec,
      dotProduct_comm,vecMulVec_smul]
  simp only [X,Matrix.smul_mul,Matrix.mul_smul,e,trace_smul,smul_smul,smul_eq_mul]
  <;> congr 1 <;> ring

lemma dr (v : Vec n) (A : Obs n) :
    (radius v:ℂ)*(A*X v).trace = q A v := by
  by_cases t : radius v=0
  · have u := radius_eq v
    rw [t,ofReal_zero,out,trace_vecMulVec,dotProduct_comm] at u
    have r : v=0 := dotProduct_star_self_eq_zero.mp u.symm
    rw [t]; simp [q,r]
  rw [X,Matrix.mul_smul,trace_smul,smul_eq_mul,mul_inv_cancel_left₀ (by exact_mod_cast t)]
  rw [out,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,q]

lemma design (A B C : Obs n) :
    (∑ p : Seed n, (mass (x p):ℂ) *
      ((A*X (x p)).trace * (B*X (x p)).trace * (C*X (x p)).trace)) =
        A.trace * B.trace * C.trace + A.trace * (C*B).trace +
        B.trace * (C*A).trace + C.trace * (B*A).trace +
        (C*(B*A)).trace + (B*(C*A)).trace := by
  have hc : (Fintype.card (Seed n):ℂ) = (48:ℂ)^n := by simp [Seed,Sample]
  apply mul_left_cancel₀ (show (48:ℂ)^n ≠ 0 by norm_num)
  rw [mul_sum]
  conv_rhs => rw [← hc,← third]
  refine sum_congr rfl fun p _ => ?_
  rw [← dr,← dr,← dr]
  simp only [mass,ofReal_div,ofReal_pow,ofReal_ofNat]
  field_simp
  <;> ring
end
end QMoment3

open scoped ComplexOrder in
theorem qubit_finite_projector_cubic_rule (n : ℕ) :
    ∃ (X : (Fin n → Fin 4 × Fin 12) → Matrix (Fin n) (Fin n) ℂ)
      (w : (Fin n → Fin 4 × Fin 12) → ℝ),
      (∀ p, 0 ≤ w p) ∧ (∀ p, (X p).PosSemidef) ∧ (∀ p, 0<w p → (X p).trace=1) ∧
      (∀ p (A : Matrix (Fin n) (Fin n) ℂ), X p*A*X p = (A*X p).trace • X p) ∧
      ∀ A B C : Matrix (Fin n) (Fin n) ℂ,
        (∑ p, (w p:ℂ) * ((A*X p).trace * (B*X p).trace * (C*X p).trace)) =
          A.trace * B.trace * C.trace + A.trace * (C*B).trace +
          B.trace * (C*A).trace + C.trace * (B*A).trace +
          (C*(B*A)).trace + (B*(C*A)).trace := by
  exact ⟨fun p => QMoment3.X (QMoment3.x p),fun p => QMoment3.mass (QMoment3.x p),
    fun p => QMoment3.mass_nn _,fun p => QMoment3.psd _,fun p => QMoment3.trX _,
    fun p => QMoment3.rank _,QMoment3.design⟩
