import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# qubit_symmetric_traceless_moment_map

Topic: quantum   Node: f8907b19d6ad

Provenance: helper lemma. OP-3544. Helper for the real symmetric example of 67087 testing the fourth moment route.

For every positive m the family QSymm.B m constructed from diagonal contrasts and real symmetric links has conjugation sum Φ(X)=(Xᵀ+tr(X)I)/2−X/(m+1) on complex square matrices of size m+1. The formula is stated entry by entry with kd the diagonal indicator.
-/

namespace QSymm
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ}
abbrev J (m : ℕ) := Fin (m+1)
abbrev Mat (m : ℕ) := Matrix (J m) (J m) ℂ
abbrev Edge (m : ℕ) := {e : J m × J m // e.1 < e.2}
abbrev Idx (m : ℕ) := Fin m ⊕ Edge m
def a (m : ℕ) : ℂ := (Real.sqrt (1/((m:ℝ)+1)):ℂ)
def b (m : ℕ) : ℂ := -(1+a m)/m
def d (i : Fin m) : J m → ℂ := Fin.cases (a m) (fun k => (if i=k then 1 else 0) + b m)
def kd (i j : J m) : ℂ := if i=j then 1 else 0
lemma aa (m : ℕ) : a m*a m = 1/((m:ℂ)+1) := by
  rw [a,← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl
lemma ab (hm : 0< m) : 1 + a m + m * b m = 0 := by
  have z : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  unfold b; field_simp; ring
lemma bb (hm : 0< m) : 2*b m + m*(b m*b m) = -1/((m:ℂ)+1) := by
  have z : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  apply mul_left_cancel₀ z
  calc
    _ = (1+m*b m)^2-1 := by ring
    _ = (-a m)^2 - 1 := by
      congr 2
      linear_combination ab hm
    _ = _ := by
      have p : (m:ℂ)+1 ≠ 0 := by exact_mod_cast (show m+1 ≠ 0 by omega)
      rw [neg_sq,sq,aa]; field_simp; ring

lemma sumD (hm : 0< m) (i : Fin m) : ∑ j, d i j = 0 := by
  rw [Fin.sum_univ_succ]
  simp [d,sum_add_distrib]
  <;> linear_combination ab hm

lemma gramD (hm : 0< m) (i j : Fin m) :
    ∑ k, d i k*d j k = if i=j then 1 else 0 := by
  rw [Fin.sum_univ_succ]
  simp [d,add_mul,mul_add,ite_mul,mul_ite,sum_add_distrib,eq_comm,aa]
  <;> linear_combination -bb hm

lemma kernelD (hm : 0< m) (i j : J m) :
    ∑ s, d s i*d s j = kd i j - 1/((m:ℂ)+1) := by
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [d,kd,aa]; field_simp <;> ring
  · simp [d,kd,mul_add,mul_ite,sum_add_distrib, Ne.symm (Fin.succ_ne_zero _)]
    linear_combination a m * ab hm - aa m
  · simp [d,kd,add_mul,ite_mul,sum_add_distrib]
    linear_combination a m * ab hm - aa m
  · simp [d,kd,add_mul,mul_add,ite_mul,mul_ite,sum_add_distrib,eq_comm]
    <;> linear_combination -bb hm
lemma realD (i : Fin m) (j : J m) : conj (d i j) = d i j := by
  cases j using Fin.cases <;> simp [d,a,b,apply_ite conj]
end
end QSymm

namespace QSymm
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
variable {m : ℕ}
def w : ℂ := (Real.sqrt (1/2) : ℂ)
lemma ww : w*w=1/2 := by
  rw [w,← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]
  norm_num
def L (e : Edge m) : Mat m :=
  Matrix.single e.val.1 e.val.2 w + Matrix.single e.val.2 e.val.1 w
lemma symmL (e : Edge m) (i j : J m) : L e j i = L e i j := by
  simp only [L,Matrix.add_apply,Matrix.single_apply]
  simp [and_comm,add_comm]
lemma realL (e : Edge m) : (L e)ᴴ = L e := by
  simp [L,w,add_comm]
lemma zeroL (e : Edge m) (i : J m) : L e i i = 0 := by
  have h := e.property
  simp only [L, Matrix.add_apply,Matrix.single_apply]
  split_ifs <;> first | omega | simp_all
lemma entry (e : Edge m) : L e e.val.1 e.val.2 = w := by
  simp [L,Matrix.single,e.property.ne]
lemma distinct {e f : Edge m} (h : e≠f) : L f e.val.1 e.val.2 = 0 := by
  have u : ¬ (e.val.1=f.val.1 ∧ e.val.2=f.val.2) := fun he =>
    h (Subtype.ext (Prod.ext he.1 he.2))
  have v : ¬ (e.val.1=f.val.2 ∧ e.val.2=f.val.1) := by
    rintro ⟨a,b⟩
    have p := e.property
    rw [a,b] at p
    exact (not_lt_of_ge f.property.le) p
  simp [L,Matrix.single_apply]
  split_ifs <;> grind

lemma gramL (e f : Edge m) : (L e * L f).trace = if e=f then 1 else 0 := by
  conv_lhs => arg 1; lhs; unfold L
  rw [Matrix.add_mul,Matrix.trace_add,Matrix.trace_single_mul,Matrix.trace_single_mul,smul_eq_mul,
    smul_eq_mul,symmL f e.val.1 e.val.2]
  split_ifs with h
  · subst f; rw [entry,ww]; norm_num
  · rw [distinct h]; ring

lemma leftK (i j k l : J m) (h : i<j) :
    (∑ e : Edge m, L e i j * L e k l) =
      (kd i k*kd j l + kd i l*kd j k)/2 := by
  let r : Edge m := ⟨(i,j),h⟩
  rw [sum_eq_single r]
  · have hh : L r i j = w := entry r
    rw [hh]
    simp only [L,r,Matrix.add_apply,Matrix.single_apply,kd,mul_add,mul_ite,ite_mul,
      ww,mul_zero,mul_one,zero_mul,one_mul]
    split_ifs <;> first | ring1 | grind
  · intro f _ hf; rw [show L f i j = 0 from distinct (e:=r) (Ne.symm hf),zero_mul]
  · simp

def B (m : ℕ) : Idx m → Mat m := Sum.elim (fun i => Matrix.diagonal (d i)) L

lemma hermB (i : Idx m) : (B m i).IsHermitian := by
  change (B m i)ᴴ = _
  cases i with
  | inl i =>
    ext j k
    by_cases h : j=k
    · subst k; simp [B,realD]
    · simp [B,h,Ne.symm h,Matrix.diagonal_apply]
  | inr e => exact realL e

lemma trB (hm : 0< m) (i : Idx m) : (B m i).trace=0 := by
  cases i with
  | inl i => simpa [B, Matrix.trace] using sumD hm i
  | inr e => simp [B,Matrix.trace,zeroL]
lemma gramB (hm : 0< m) (i j : Idx m) :
    (B m i * B m j).trace = if i=j then 1 else 0 := by
  cases i <;> cases j <;>
    simp [B,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul,Matrix.mul_diagonal,
      Matrix.trace,zeroL,gramD hm]
  <;> simpa [Matrix.trace] using gramL _ _
lemma kernelB (hm : 0< m) (i j k l : J m) :
    (∑ a, B m a i j * B m a k l) =
    (kd i k * kd j l + kd i l * kd j k)/2 - kd i j * kd k l/((m:ℂ)+1) := by
  rw [Fintype.sum_sum_type]
  simp only [B,Sum.elim_inl,Sum.elim_inr]
  rcases lt_trichotomy i j with h|h|h
  · simp [leftK i j k l h,Matrix.diagonal_apply_ne _ h.ne,show kd i j=0 by simp [kd,h.ne]]
  · subst j
    by_cases e : k=l
    · subst l
      simp [zeroL,kernelD hm]
      simp [kd]
    · simp [zeroL,Matrix.diagonal_apply_ne _ e]
      simp [kd,e]; split_ifs <;> simp_all <;> ring
  · simp only [symmL _ j i, leftK j i k l h, Matrix.diagonal_apply_ne _ h.ne',
      zero_mul,sum_const_zero,zero_add,show kd i j = 0 by simp [kd,h.ne']]
    ring
end
end QSymm

namespace QSymm
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
variable {m : ℕ}
def fac (m : ℕ) : ℝ := 1/2 - 1/(m+1)
def phi (X : Mat m) := ∑ a, B m a * X * B m a

lemma act (hm : 0< m) (X : Mat m) (i j : J m) :
    phi X i j = X j i / 2 + kd i j * X.trace / 2 - X i j / ((m:ℂ)+1) := by
  have expand (a : Idx m) : (B m a * X * B m a) i j =
      ∑ k, ∑ l, B m a i k * B m a l j * X k l := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [phi,Matrix.sum_apply]
  simp_rw [expand]
  rw [sum_comm]
  have p (k : J m) :
      (∑ a, ∑ l, B m a i k * B m a l j * X k l) =
      ∑ l, ((kd i l*kd k j+kd i j*kd k l)/2-kd i k*kd l j/((m:ℂ)+1))*X k l := by
    rw [sum_comm]
    exact sum_congr rfl fun l _ => by rw [← sum_mul,kernelB hm]
  simp_rw [p]
  simp only [sub_mul,add_div,add_mul,div_mul_eq_mul_div,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.sum_div, mul_assoc]
  simp [kd,ite_mul,mul_ite,Matrix.trace,Finset.mul_sum]

lemma symmB (a : Idx m) (i j : J m) : B m a j i = B m a i j := by
  cases a with
  | inl s =>
    by_cases e : i=j
    · rw [e]
    · simp [B,e,Ne.symm e,Matrix.diagonal_apply]
  | inr s => exact symmL s i j

lemma onB (hm : 0< m) (a : Idx m) : phi (B m a) = (fac m:ℂ) • B m a := by
  ext i j
  rw [act hm,trB hm, symmB a i j,Matrix.smul_apply,smul_eq_mul,fac]
  push_cast
  ring

lemma momentB (hm : 0< m) :
    (∑ i, ∑ j, (B m i * B m j * B m i * B m j).trace.re) =
      (Fintype.card (Idx m):ℝ)*fac m := by
  have h (i : Idx m) : (∑ j, (B m i * B m j * B m i * B m j).trace.re) = fac m := by
    have e : ∑ j, B m i * B m j * B m i * B m j = B m i * phi (B m i) := by
      simp only [phi, Matrix.mul_sum, Matrix.mul_assoc]
    rw [← re_sum,← Matrix.trace_sum, e,onB hm,Matrix.mul_smul,Matrix.trace_smul,gramB hm]
    simp
  simp [h]

lemma count (hm : 0< m) :
    2 * (Fintype.card (Idx m)+1) = (m+1)*(m+2) := by
  have t : (phi (1:Mat m)).trace = (Fintype.card (Idx m):ℂ) := by
    simp [phi,Matrix.trace_sum,gramB hm]
  have e (i : J m) : phi (1:Mat m) i i =
      1/2 + ((m:ℂ)+1)/2 - 1/((m:ℂ)+1) := by
    rw [act hm]
    simp [kd,J]
  unfold Matrix.trace at t
  simp only [diag_apply,e,sum_const,card_univ,J,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at t
  have nn : (m:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
  have tc : 2 * ((Fintype.card (Idx m):ℂ)+1) = ((m:ℂ)+1)*(m+2) := by
    rw [← t]; field_simp; ring
  exact_mod_cast tc
end
end QSymm

theorem qubit_symmetric_traceless_moment_map {m : ℕ} (hm : 0< m) (X : QSymm.Mat m) (i j : QSymm.J m) :
    QSymm.phi X i j = X j i / 2 + QSymm.kd i j * X.trace / 2 - X i j / ((m:ℂ)+1) := by exact QSymm.act hm X i j
