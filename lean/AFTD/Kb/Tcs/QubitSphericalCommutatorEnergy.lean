import AFTD.Prelude
import AFTD.Kb.Tcs.QubitSphericalDimensionObstruction
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G

/-!
# qubit_spherical_commutator_energy

Topic: quantum   Node: daa9ce115cef

Provenance: original. Related work: OP-3544 and arXiv:2612.14414 equation (3). The arXiv:2002.05010 identity for the four-sphere in Section 3.2, (76)–(78), gives a flat family on four levels. Experiments 67164 and 67180 suggest asking for a sharp lower bound on the commutator energy of general such families.

For r positive, m arbitrary and A any family of m trace-orthonormal traceless complex Hermitian r by r matrices, suppose that for every complex column x the sum of the squares of xᴴ Aᵢ x equals c times (xᴴx)² for a positive real c. Then the sum over ordered pairs of squared Frobenius norms of the commutators is at least 5cr². Equality holds if and only if r=4 and m=5.
-/

namespace QUniform
open Matrix Finset Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
variable {m r : ℕ}
def avg (A : Fam r m) (X : Mat r) := ∑ i, A i * X * A i
def part (A : Fam r m) (X : Mat r) := ∑ i, (A i * X).trace • A i
lemma channel {A : Fam r m} {c : ℝ} (h : flat A c) (X : Mat r) :
    avg A X + part A X = (c:ℂ) • (X + X.trace • 1) := by
  ext i j
  have term (a : Fin m) :
      (A a * X * A a) i j + ((A a * X).trace • A a) i j =
      ∑ k, ∑ l, (A a i k*A a l j+A a i j*A a l k)*X k l := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.trace,diag_apply,
      Finset.mul_sum,Finset.sum_mul,add_mul,sum_add_distrib]
    congr 1
    · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    · rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [avg,part,Matrix.add_apply,Matrix.sum_apply,Matrix.sum_apply,← sum_add_distrib]
  simp_rw [term]
  rw [sum_comm]
  have u (k : Fin r) :
      (∑ a, ∑ l, (A a i k*A a l j+A a i j*A a l k)*X k l) =
        ∑ l, (c:ℂ)*(kd i k*kd l j+kd i j*kd l k)*X k l := by
    rw [sum_comm]
    exact sum_congr rfl fun l _ => by rw [← sum_mul,sum_add_distrib,← dot,← dot,polar h]
  simp_rw [u]
  simp only [mul_add, add_mul,sum_add_distrib]
  simp [kd,ite_mul,mul_ite,Matrix.trace,Matrix.one_apply,Finset.mul_sum,mul_assoc,mul_add]

lemma size {A : Fam r m} {c : ℝ} (h : flat A c)
    (ht : ∀ i, (A i).trace=0) :
    ∑ i, A i * A i = ((c:ℂ)*((r:ℂ)+1)) • (1:Mat r) := by
  have p := channel h 1
  simpa [avg,part,ht,add_smul,mul_smul,add_comm] using p

lemma diff {A : Fam r m} {c : ℝ} (h : flat A c)
    (ht : ∀ i, (A i).trace=0) (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0) (i : Fin m) :
    avg A (A i) = ((c:ℂ)-1) • A i := by
  have p : part A (A i) = A i := by simp [part,hg,ite_smul]
  have g := channel h (A i)
  rw [p,ht,zero_smul,add_zero] at g
  rw [sub_smul,one_smul]
  exact eq_sub_of_add_eq g

lemma scale {A : Fam r m} {c : ℝ} (h : flat A c)
    (ht : ∀ i, (A i).trace=0) (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0) :
    (m:ℝ)=c*(r+1)*r := by
  apply Complex.ofReal_injective
  have p := congrArg Matrix.trace (size h ht)
  simpa [Matrix.trace_sum,hg] using p

def normC (U W : Mat r) := ((U*W-W*U)ᴴ * (U*W-W*U)).trace
lemma cost (U W : Mat r) (hu : U.IsHermitian) (hw : W.IsHermitian) :
    normC U W = 2*((U*U*(W*W)).trace - (U*(W*U*W)).trace) := by
  have p : (W*U*(U*W)).trace = (U*U*(W*W)).trace := by
    rw [Matrix.mul_assoc,Matrix.trace_mul_comm W]
    simp only [Matrix.mul_assoc]
  have q : (U*W*(W*U)).trace = (U*U*(W*W)).trace := by
    rw [← Matrix.mul_assoc,Matrix.trace_mul_comm _ U]
    simp only [Matrix.mul_assoc]
  have t : (W*U*(W*U)).trace = (U*(W*U*W)).trace := by
    rw [← Matrix.mul_assoc,Matrix.trace_mul_comm _ U]
  rw [normC,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,hu.eq,hw.eq,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_sub,
    Matrix.trace_sub,p,q,t]
  simp only [Matrix.mul_assoc]
  ring

lemma normal {A : Fam r m} {c : ℝ} (h : flat A c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0) :
    ∑ i, ∑ j, (normC (A i) (A j)).re = 2*m*(1+c*r) := by
  have p (i : Fin m) :
      ∑ j, normC (A i) (A j) = 2*(1+(c:ℂ)*r) := by
    simp only [fun j => cost (A i) (A j) (ha i) (ha j),← mul_sum,sum_sub_distrib,
      ← Matrix.trace_sum,← Matrix.mul_sum]
    rw [size h ht,← avg,diff h ht hg]
    simp [Matrix.mul_smul,hg]
    <;> ring
  simp only [← re_sum,p,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num [mul_re]
  <;> ring
end
end QUniform

namespace QUniform
open Matrix Finset Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {m r : ℕ}
lemma rigidity {s t m : ℕ} (e : s ≤ t) (a : s*t+1≤ m) (b : 2*t+1≤ m)
    (z : 0< s+t) (l : 2*(m+1) ≤ 3*(s+t)) :
    s+t=4 ∧ m=5 := by
  by_cases h : s≤2
  · omega
  · have q : 3 ≤ s := by omega
    exfalso; nlinarith [Nat.mul_le_mul_right t q]

lemma dim_eq {A : Fam r m} {c : ℝ} (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (ht : ∀ i, (A i).trace=0) (p : 0< c) (z : 0< r)
    (l : 2*(m+1) ≤ 3*r) : r=4 ∧ m=5 := by
  obtain ⟨U,x,hu,hd⟩ := adapt h ha ⟨0,z⟩
  have hz := moving h U hu
  have hh : ∀ i, (move A U i).IsHermitian := by
    intro i
    change (move A U i)ᴴ=move A U i
    simp [move,(ha i).eq,Matrix.mul_assoc]
  have tr (i : Fin m) : (move A U i).trace=0 := by
    rw [move,Matrix.trace_mul_cycle,mul_eq_one_comm.mp hu,Matrix.one_mul,ht]
  obtain ⟨a,b⟩ := dims hz hh p x hd
  have d := rigidity (balance hz hh tr p x) a b (by rw [sum_st]; exact z) (by rw [sum_st]; exact l)
  rw [sum_st] at d
  exact d

lemma result (r m : ℕ) (hr : 0< r) (A : Fam r m) (c : ℝ) (p : 0< c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (h : flat A c) :
    5*c*(r:ℝ)^2 ≤ ∑ i, ∑ j, (normC (A i) (A j)).re ∧
    ((∑ i, ∑ j, (normC (A i) (A j)).re) = 5*c*(r:ℝ)^2 ↔ r=4 ∧ m=5) := by
  rw [normal h ha ht hg]
  have e := scale h ht hg
  have q : (0:ℝ)< r := by exact_mod_cast hr
  have eq : 2*(m:ℝ)*(1+c*r)-5*c*r^2 = c*r*(2*(m+1)-3*r) := by
    linear_combination 2*e
  have d : 3*(r:ℝ) ≤ 2*(m+1) := by exact_mod_cast dimension h ha ht p
  constructor
  · linarith only [eq,mul_nonneg (mul_pos p q).le (sub_nonneg.mpr d)]
  · constructor
    · intro he
      apply dim_eq h ha ht p hr
      have u := (mul_eq_zero.mp (show c*r*(2*(m+1)-3*r)=0 by rw [← eq,he,sub_self])).resolve_left
        (mul_pos p q).ne'
      exact_mod_cast le_of_eq (sub_eq_zero.mp u)
    · rintro ⟨rfl,rfl⟩
      norm_num at eq ⊢
      linarith only [eq]
end
end QUniform

theorem qubit_spherical_commutator_energy (r m : ℕ) (hr : 0 < r) (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (p : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (h : (∀ x : Matrix (Fin r) Unit ℂ,
      ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ)*((x.conjTranspose * x) () ())^2)) :
    5*c*(r:ℝ)^2 ≤ (∑ i, ∑ j, ((A i * A j - A j * A i).conjTranspose * (A i * A j - A j * A i)).trace.re) ∧
      ((∑ i, ∑ j, ((A i * A j - A j * A i).conjTranspose * (A i * A j - A j * A i)).trace.re) = 5*c*(r:ℝ)^2 ↔ r=4 ∧ m=5) := by
  apply QUniform.result r m hr A c p ha ht hg
  intro x
  simpa only [QUniform.f,Matrix.mul_one] using h x
