import AFTD.Prelude
import AFTD.Kb.Tcs.QubitSymmetricTracelessMomentMap
import AFTD.Kb.Tcs.QubitSymmetricSupportFourthMomentDeficit
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# qubit_plane_packing_full_block_obstruction

Topic: quantum   Node: 40f7864f5430

Provenance: original. Related work: OP-3544, testing a simultaneous bound for coordinate two-planes in the critical case of arXiv:2612.14414 Eq. (3). Full blocks from experiments 72268 and 72272, using qubit_symmetric_traceless_moment_map.

For each r≥2 and n=r², there are n−1 trace-orthonormal traceless Hermitian n by n matrices such that in any unitary basis and for any permutation σ and real t≥0, the sum over i and the matrices B in this basis of |B_ii−B_{σ(i)σ(i)}|²/2 + 2|B_{iσ(i)}|² + 2t|B_ii|² is at least 2(1−1/r)(1+t).
-/

namespace QPack
open Matrix Finset Complex QSymm
open scoped ComplexConjugate ComplexOrder
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {m n : ℕ}
abbrev Labs (m : ℕ) := Idx m ⊕ Edge m
def H (e : Edge m) : Mat m :=
  Matrix.single e.val.1 e.val.2 (I*w) - Matrix.single e.val.2 e.val.1 (I*w)
def F (m : ℕ) : Labs m → Mat m := Sum.elim (B m) H

lemma skew (e : Edge m) (i j) : H e j i = -H e i j := by
  simp [H,Matrix.single_apply,and_comm,neg_sub]

lemma evalH (e : Edge m) : H e e.val.1 e.val.2 = I*w := by
  simp [H,Matrix.single,e.property.ne]

lemma diffH {e f : Edge m} (h : e ≠ f) : H f e.val.1 e.val.2=0 := by
  have u : ¬ (e.val.1=f.val.1 ∧ e.val.2=f.val.2) := fun he =>
    h (Subtype.ext (Prod.ext he.1 he.2))
  have v : ¬ (e.val.1=f.val.2 ∧ e.val.2=f.val.1) := by
    rintro ⟨a,b⟩
    have p := e.property
    rw [a,b] at p
    exact (not_lt_of_ge f.property.le) p
  simp [H,Matrix.single_apply]
  split_ifs <;> grind

lemma hh (e f : Edge m) : (H e*H f).trace = if e=f then 1 else 0 := by
  conv_lhs => arg 1; lhs; unfold H
  rw [Matrix.sub_mul,Matrix.trace_sub,Matrix.trace_single_mul,Matrix.trace_single_mul,smul_eq_mul,
    smul_eq_mul,skew f e.val.1 e.val.2]
  split_ifs with h
  · subst f; rw [evalH]
    linear_combination (-2*w^2) * I_sq + 2*ww
  · rw [diffH h]; ring
lemma hb (e : Edge m) (i : Idx m) : (H e*B m i).trace=0 := by
  rw [H,Matrix.sub_mul,trace_sub,trace_single_mul,trace_single_mul,
    symmB i e.val.1 e.val.2,sub_self]
lemma hg (hm : 0 < m) (i j : Labs m) :
    (F m i*F m j).trace=if i=j then 1 else 0 := by
  have y (e : Edge m) (i : Idx m) : (B m i*H e).trace=0 := by rw [trace_mul_comm,hb]
  cases i <;> cases j <;> simp [F,gramB hm,hh,hb,y]
lemma ht (hm : 0 < m) (i : Labs m) : (F m i).trace=0 := by
  cases i with
  | inl i => exact trB hm i
  | inr e =>
    have d (i) : H e i i=0 := by linear_combination (1/2:ℂ)*skew e i i
    change (H e).trace=0
    simp [Matrix.trace,d]
lemma hermF (i : Labs m) : (F m i).IsHermitian := by
  cases i with
  | inl i => exact hermB i
  | inr e =>
    change (H e)ᴴ = H e
    simp [H,w,sub_eq_add_neg,Matrix.single_neg,add_comm]
lemma numLabs (hm : 0 < m) : Fintype.card (Labs m)+1 = (m+1)^2 := by
  have t := QSymm.count hm
  simp only [Labs,Idx,Fintype.card_sum,Fintype.card_fin] at t ⊢
  linarith only [t]

lemma left (i j k l : QSymm.J m) (u : i<j) :
    (∑ e : Edge m, H e i j * H e k l) = (kd i l*kd j k-kd i k*kd j l)/2 := by
  let r : Edge m := ⟨(i,j),u⟩
  rw [sum_eq_single r]
  · have hh : H r i j=I*w := evalH r
    rw [hh]
    have h : I*w*(I*w)=-(1/2) := by
      linear_combination (w^2) * I_sq - ww
    simp only [H,r,Matrix.sub_apply,Matrix.single_apply,kd,mul_sub,mul_ite,ite_mul,h,
      mul_zero,mul_one,zero_mul,one_mul]
    split_ifs <;> first | ring1 | grind
  · intro e _ ne
    exact mul_eq_zero_of_left (diffH (e:=r) ne.symm) _
  · simp

lemma kernel (hm : 0 < m) (i j k l : QSymm.J m) :
    (∑ a, F m a i j * F m a k l) = kd i l*kd j k-kd i j*kd k l/((m:ℂ)+1) := by
  rw [Fintype.sum_sum_type]
  simp only [F,Sum.elim_inl,Sum.elim_inr,kernelB hm]
  rcases lt_trichotomy i j with h|h|h
  · rw [left i j k l h];ring
  · subst j
    have d (e : Edge m) : H e i i=0 := by linear_combination (1/2:ℂ)*skew e i i
    simp only [d,zero_mul,sum_const_zero]
    ring
  · simp only [skew _ j i,neg_mul,sum_neg_distrib,left j i k l h]
    ring

lemma phiF (hm : 0 < m) (X : Mat m) :
    (∑ a, F m a * X * F m a) =
      X.trace • (1 : Mat m) - (1/((m:ℂ)+1)) • X := by
  ext i j
  have expand (a : Labs m) : (F m a * X * F m a) i j =
      ∑ k, ∑ l, F m a i k * F m a l j * X k l := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [Matrix.sum_apply]
  simp_rw [expand]
  rw [sum_comm]
  have p (k : QSymm.J m) :
      (∑ a, ∑ l, F m a i k * F m a l j * X k l) =
      ∑ l, (kd i j*kd k l-kd i k*kd l j/((m:ℂ)+1))*X k l := by
    rw [sum_comm]
    exact sum_congr rfl fun l _ => by rw [← sum_mul,kernel hm]
  simp_rw [p]
  simp only [sub_mul,div_mul_eq_mul_div,sum_sub_distrib,← sum_div,mul_assoc]
  simp [kd,ite_mul,mul_ite,Matrix.trace,Finset.mul_sum,Matrix.one_apply]
  <;> ring

abbrev Rect (m n : ℕ) := Matrix (QSymm.J m) (Fin n) ℂ

def C (Y : Rect m n) (s : Labs m) := Yᴴ * F m s * Y
def G (Y : Rect m n) := Yᴴ * Y
def mass (Y : Rect m n) (i : Fin n) := (G Y i i).re
def b (m : ℕ) : ℝ := 1/((m:ℝ)+1)

lemma cv (hm : 0 < m) (Y : Rect m n) (Z : Matrix (Fin n) (Fin n) ℂ) :
    (∑ i, C Y i * Z * C Y i) = (Z*G Y).trace • G Y -
      (b m:ℂ) • (G Y*Z*G Y) := by
  have e : (∑ i, C Y i * Z * C Y i) =
      Yᴴ*(∑ i, F m i * (Y*Z*Yᴴ) * F m i)*Y := by
    simp only [C,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
  rw [e,phiF hm,Matrix.trace_mul_cycle,trace_mul_comm (Yᴴ*Y)]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,G,b,ofReal_div,ofReal_one,ofReal_add,ofReal_natCast,Matrix.mul_assoc]

lemma cov (hm : 0 < m) (Y : Rect m n) (i j k l : Fin n) :
    ∑ a, C Y a i j * C Y a k l = G Y k j*G Y i l -
      (b m:ℂ)*(G Y i j*G Y k l) := by
  have e (M : Matrix (Fin n) (Fin n) ℂ) :
      (M * Matrix.single j k (1:ℂ) * M) i l = M i j * M k l := by
    simp [Matrix.mul_apply,Matrix.single_apply,ite_and,mul_ite,ite_mul]
  have h := congrFun (congrFun (cv hm Y (Matrix.single j k (1:ℂ))) i) l
  simpa only [Matrix.sum_apply,e,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    trace_single_mul,one_mul] using h

lemma cstar (Y : Rect m n) (a : Labs m) (i j : Fin n) :
    conj (C Y a i j) = C Y a j i :=
  congrFun (congrFun (Matrix.isHermitian_conjTranspose_mul_mul Y (hermF a)).eq j) i
lemma gstar (Y : Rect m n) (i j : Fin n) : conj (G Y i j) = G Y j i :=
  congrFun (congrFun (Matrix.posSemidef_conjTranspose_mul_self Y).isHermitian.eq j) i
lemma diagG (Y : Rect m n) (i : Fin n) : G Y i i = (mass Y i:ℂ) := by
  have e := congrArg Complex.im (gstar Y i i)
  rw [conj_im] at e
  exact Complex.ext rfl (by rw [ofReal_im];linarith)
lemma cs (Y : Rect m n) (i j : Fin n) :
    normSq (G Y i j) ≤ mass Y i * mass Y j := by
  have p : (G Y).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Y
  let u : Fin 2 → Fin n := fun a => if a=0 then i else j
  have t := (p.submatrix u).det_nonneg
  rw [Matrix.det_fin_two] at t
  simp only [Matrix.submatrix_apply,u,if_true,one_ne_zero,if_false] at t
  rw [diagG Y i,diagG Y j,← gstar Y i j,mul_conj,← ofReal_mul,← ofReal_sub] at t
  simpa only [ofReal_re,sub_nonneg] using (Complex.nonneg_iff.mp t).1

lemma sqij (hm : 0 < m) (Y : Rect m n) (i j : Fin n) :
    (∑ a, normSq (C Y a i j)) = mass Y i*mass Y j-b m*normSq (G Y i j) := by
  apply ofReal_injective
  simp only [ofReal_sum,ofReal_sub,ofReal_mul]
  have d (a : Labs m) : (normSq (C Y a i j):ℂ) = C Y a i j * C Y a j i := by
    rw [← cstar Y a i j,mul_conj]
  simp only [d,cov hm,diagG]
  rw [← gstar Y i j,mul_conj,mul_comm (mass Y j:ℂ)]
lemma sqii (hm : 0 < m) (Y : Rect m n) (i : Fin n) :
    (∑ a, normSq (C Y a i i)) = (1-b m)*(mass Y i)^2 := by
  rw [sqij hm,diagG,normSq_ofReal];ring
lemma mix (hm : 0 < m) (Y : Rect m n) (i j : Fin n) :
    (∑ a, (C Y a i i * conj (C Y a j j)).re) =
      normSq (G Y i j)-b m*(mass Y i*mass Y j) := by
  simp only [cstar,← re_sum,cov hm]
  rw [diagG Y i,diagG Y j,← gstar Y i j,← normSq_eq_conj_mul_self,← ofReal_mul,
    ← ofReal_mul,← ofReal_sub,ofReal_re]

def cost {ι : Type} [Fintype ι] (M : ι → Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :=
  ∑ a, (normSq (M a i i-M a j j)/2 + 2*normSq (M a i j))

lemma point (hm : 0 < m) (Y : Rect m n) (i j : Fin n) :
    (1-b m)/2 * (mass Y i+mass Y j)^2 ≤ cost (C Y) i j := by
  simp only [cost,normSq_sub,sum_add_distrib,← sum_div,sum_sub_distrib,← mul_sum,
    sqii hm Y i,sqii hm Y j,mix hm Y i j,sqij hm Y i j]
  have p := cs Y i j
  have z : 0≤b m := by unfold b; positivity
  linarith only [p,mul_le_mul_of_nonneg_left p z]

lemma mean_sq (u : Fin n → ℝ) (t : ℝ) (h : ∑ i, u i=t)
    (hn : 0<n) : t^2/(n:ℝ) ≤ ∑ i, u i^2 := by
  have q := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) (fun _ => (1:ℝ)) u
  rw [div_le_iff₀ (by positivity : 0<(n:ℝ)),mul_comm]
  simpa only [one_mul,h,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using q

lemma total (hm : 0 < m) (hn : n=(m+1)^2) (Y : Rect m n) (h : Y*Yᴴ=1)
    (σ : Equiv.Perm (Fin n)) (t : ℝ) (ht : 0≤t) :
    2*(1-b m)*(1+t) ≤ (∑ i, cost (C Y) i (σ i)) +
      2*t*∑ i, ∑ a, normSq (C Y a i i) := by
  have npos : 0<n := by rw [hn]; positivity
  have zn : (n:ℝ) = ((m:ℝ)+1)^2 := by exact_mod_cast hn
  have hmass : (∑ i, mass Y i) = (m:ℝ)+1 := by
    have q := congrArg Complex.re (Matrix.trace_mul_comm Yᴴ Y)
    rw [h] at q
    simpa [Matrix.trace,Complex.re_sum,mass,G,QSymm.J] using q
  have hp : (∑ i, (mass Y i + mass Y (σ i))) = 2*((m:ℝ)+1) := by
    rw [sum_add_distrib,Equiv.sum_comp σ (mass Y),hmass]; ring
  have v := mean_sq (mass Y) _ hmass npos
  have w := mean_sq (fun i => mass Y i + mass Y (σ i)) _ hp npos
  rw [zn,div_self (by positivity)] at v
  rw [zn,mul_pow,mul_div_cancel_right₀ _ (by positivity)] at w
  have z : 0 ≤ 1-b m := sub_nonneg.mpr
    ((div_le_one (by positivity : 0<(m:ℝ)+1)).mpr (by simp))
  have f := sum_le_sum (s:=univ) fun i _ => point hm Y i (σ i)
  rw [← mul_sum] at f
  simp only [sqii hm,← mul_sum]
  linarith only [f,mul_le_mul_of_nonneg_left w z,
    mul_le_mul_of_nonneg_left v (mul_nonneg ht z)]

lemma example_full (m n : ℕ) (hm : 0 < m) (hn : n=(m+1)^2) :
    ∃ A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ,
    (∀ i, (A i).IsHermitian) ∧ (∀ i, (A i).trace=0) ∧
    (∀ i j, (A i*A j).trace=if i=j then 1 else 0) ∧
    ∀ U : Matrix (Fin n) (Fin n) ℂ, Uᴴ*U=1 →
    ∀ σ : Equiv.Perm (Fin n), ∀ t : ℝ, 0≤t →
    2*(1-b m)*(1+t) ≤ (∑ i, cost (fun a => Uᴴ*A a*U) i (σ i)) +
      2*t*∑ i, ∑ a, normSq ((Uᴴ*A a*U) i i) := by
  have h : m+1≤n := hn.symm ▸ (by nlinarith : m+1 ≤ (m+1)^2)
  let T := QSymm.slot h
  have p : Tᴴ*T=1 := QSymm.iso h
  have c : Fintype.card (Fin (n-1))=Fintype.card (Labs m) := by
    rw [Fintype.card_fin,hn,← numLabs hm]
    omega
  let e := Fintype.equivOfCardEq c
  let A := fun i => T*F m (e i)*Tᴴ
  refine ⟨A,fun i => Matrix.isHermitian_mul_mul_conjTranspose _ (hermF _),?_,?_,?_⟩
  · intro i; unfold A; rw [QSymm.tr T p,ht hm]
  · intro i j
    unfold A
    simp only [QSymm.comp T p,QSymm.tr T p,hg hm,e.injective.eq_iff]
  intro U hu σ t hp
  let Y := Tᴴ*U
  have z : Y*Yᴴ=1 := by
    unfold Y
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc U,
      mul_eq_one_comm.mp hu,Matrix.one_mul,p]
  have d (i) : Uᴴ*A i*U = C Y (e i) := by
    simp only [A,C,Y,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  have f (i) : cost (fun j => Uᴴ*A j*U) i (σ i) = cost (C Y) i (σ i) := by
    simp only [cost,d]
    exact Equiv.sum_comp e (fun a => normSq (C Y a i i-C Y a (σ i) (σ i))/2 +
      2*normSq (C Y a i (σ i)))
  have g (i) : (∑ a, normSq ((Uᴴ*A a*U) i i)) = ∑ a, normSq (C Y a i i) := by
    simp only [d]
    exact Equiv.sum_comp e (fun a => normSq (C Y a i i))
  simp_rw [f,g]
  exact total hm hn Y z σ t hp
end
end QPack

theorem qubit_plane_packing_full_block_obstruction (r n : ℕ) (hr : 2≤r) (hn : n=r^2) :
    ∃ A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ,
    (∀ i, (A i).IsHermitian) ∧ (∀ i, (A i).trace=0) ∧
    (∀ i j, (A i*A j).trace=if i=j then 1 else 0) ∧
    ∀ U : Matrix (Fin n) (Fin n) ℂ, U.conjTranspose * U=1 →
    ∀ σ : Equiv.Perm (Fin n), ∀ t : ℝ, 0≤t →
    let B := fun j => U.conjTranspose * A j * U
    2*(1-1/(r:ℝ))*(1+t) ≤
      (∑ i, ∑ j, (Complex.normSq (B j i i-B j (σ i) (σ i))/2 + 2*Complex.normSq (B j i (σ i)))) +
      2*t*∑ i, ∑ j, Complex.normSq (B j i i) := by
  cases r with
  | zero => omega
  | succ m =>
    rw [Nat.cast_succ]
    exact QPack.example_full m n (by omega) hn
