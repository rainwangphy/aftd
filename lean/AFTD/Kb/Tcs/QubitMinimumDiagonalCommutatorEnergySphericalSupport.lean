import AFTD.Prelude
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitCompressionLossOffDiagonalUpperBound
import AFTD.Kb.Tcs.QubitCompressionLossStrictNearDiagonal
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.QubitCompressionLossZeroOfQuadraticExpectationLength
import AFTD.Kb.Tcs.G

/-!
# qubit_minimum_diagonal_commutator_energy_spherical_support

Topic: quantum   Node: 022331d0b266

Provenance: original. Related work: OP-3544 and arXiv:2612.14414 equation (3). The arXiv:2002.05010 identity for the four-sphere in Section 3.2, (76)–(78), gives a flat family on four levels. Experiments 67164 and 67180 suggest asking for a sharp lower bound on the commutator energy of general such families.

Let n≥4 and r>0. Consider n−1 trace-orthonormal traceless Hermitian complex r by r matrices Bᵢ such that for every complex column x the sum of the squares of xᴴ Bᵢ x is c(xᴴx)² for some fixed positive real c. Suppose X is an r by n complex matrix with XXᴴ equal to the identity of size r and Aᵢ=Xᴴ Bᵢ X. Let D(A) denote the sum over indices and diagonal positions of the squared moduli of the diagonal entries. Suppose that for every complex n by n matrix U with UᴴU=I, D(A) is at most D of the family Uᴴ Aᵢ U. Then nD(A)=cr². The sum over all ordered pairs of the squared Frobenius norms of the commutators Aᵢ Aⱼ−Aⱼ Aᵢ is at least 5nD(A), with equality if and only if r=4 and n=6.
-/

namespace QUniform
open Matrix Finset Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {n r : ℕ}

lemma constant_diag (hn : 2 ≤ n) (P : Mat n) (hP : P.IsHermitian) :
    ∃ U : Mat n, Uᴴ*U=1 ∧ ∀ j, (Uᴴ*P*U) j j = P.trace/(n:ℂ) := by
  let Y : Mat n := hP.eigenvectorUnitary
  let d := hP.eigenvalues
  have hy : Yᴴ*Y=1 := by
    simpa [Y,Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hP.eigenvectorUnitary
  have ev : P=Y*dg d*Yᴴ := by
    simpa [Y,d,dg,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_def]
      using hP.spectral_theorem
  have tr : P.trace=(dg d).trace := by rw [ev,Matrix.trace_mul_cycle,hy,Matrix.one_mul]
  obtain ⟨u,hu⟩ := QAverage.fourier n hn
  let s := (Real.sqrt (n:ℝ))⁻¹
  have hs : s*s*n=1 := by
    unfold s
    rw [← mul_inv,Real.mul_self_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]
  let W := QAverage.W u s 0
  have wm (i j : Fin n) : conj (W i j)*W i j = ((n:ℂ))⁻¹ := by
    rw [← normSq_eq_conj_mul_self]
    simp only [W,QAverage.W,Matrix.of_apply,normSq_mul,QAverage.phase_one,hu.1 j i,
      normSq_ofReal,mul_one]
    rw [eq_inv_of_mul_eq_one_left hs,ofReal_inv,ofReal_natCast]
  refine ⟨Y*W,?_,?_⟩
  · rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Wᴴ,hy,Matrix.mul_one]
    exact QAverage.W_unit u s 0 hu hs
  intro j
  have e : (Y*W)ᴴ*P*(Y*W) = Wᴴ*(dg d)*W := by
    rw [ev,conjTranspose_mul]
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc Yᴴ Y,hy,Matrix.one_mul]
  rw [e,tr]
  simp only [dg,Matrix.mul_apply,Matrix.conjTranspose_apply,← starRingEnd_apply,
    Matrix.diagonal_apply,ite_mul,mul_ite,mul_zero,zero_mul,sum_ite_eq',sum_ite_eq,mem_univ,if_true,
    Matrix.trace_diagonal,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  rw [mul_right_comm,wm,div_eq_mul_inv,mul_comm]

end
end QUniform

namespace QUniform
open Matrix Finset Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {n r : ℕ}
abbrev Rect (r n : ℕ) := Matrix (Fin r) (Fin n) ℂ
def promote (X : Rect r n) (B : Mat r) := Xᴴ*B*X
lemma prom_mul (X : Rect r n) (h : X*Xᴴ=1) (B H : Mat r) :
    promote X B * promote X H = promote X (B*H) := by
  simp only [promote,Matrix.mul_assoc,← Matrix.mul_assoc X Xᴴ,h,Matrix.one_mul]
lemma prom_cost (X : Rect r n) (h : X*Xᴴ=1) (B H : Mat r) :
    normC (promote X B) (promote X H) = normC B H := by
  have sub (B H : Mat r) : promote X B - promote X H = promote X (B-H) := by
    simp [promote,Matrix.mul_sub,Matrix.sub_mul]
  have ht (B : Mat r) : (promote X B).trace = B.trace := by
    rw [promote,Matrix.trace_mul_cycle,h,Matrix.one_mul]
  have he (B : Mat r) : (promote X B)ᴴ=promote X Bᴴ := by simp [promote,Matrix.mul_assoc]
  rw [normC,prom_mul X h,prom_mul X h,sub,he,prom_mul X h,ht,normC]

lemma flatdiag (B : Fam r (n-1)) (c : ℝ) (h : flat B c)
    (ha : ∀ i,(B i).IsHermitian) (X : Rect r n) (j : Fin n) :
    (↑(∑ i, normSq ((promote X (B i)) j j)):ℂ) = (c:ℂ)*((Xᴴ*X) j j)^2 := by
  have he (i : Fin (n-1)) : conj ((promote X (B i)) j j) = (promote X (B i)) j j := by
    have t : (promote X (B i))ᴴ=promote X (B i) := by simp [promote,(ha i).eq,Matrix.mul_assoc]
    exact congrFun (congrFun t j) j
  have e1 (M : Mat r) : f M (X*e j) (X*e j) = (promote X M) j j := by
    rw [← val (promote X M) j j]
    simp only [promote,f,conjTranspose_mul,Matrix.mul_assoc]
  simp only [ofReal_sum,normSq_eq_conj_mul_self,he,← sq]
  have l := h (X*e j)
  simp only [e1] at l
  rw [l,promote,Matrix.mul_one]

lemma spread (hn : 2 ≤ n) (B : Fam r (n-1)) (c : ℝ) (h : flat B c)
    (ha : ∀ i,(B i).IsHermitian) (X : Rect r n) (hx : X*Xᴴ=1) :
    ∃ U : Mat n, Uᴴ*U=1 ∧
      (n:ℝ) * QFlat.diagMass (n:=n) (QFlat.changeBasis (fun i => promote X (B i)) U)
      = c*r^2 := by
  have e : (Xᴴ*X).IsHermitian := by
    change (Xᴴ*X)ᴴ=_
    simp
  obtain ⟨U,hu,d⟩ := constant_diag hn _ e
  have tr : (Xᴴ*X).trace=(r:ℂ) := by rw [Matrix.trace_mul_comm,hx]; simp
  have g (j : Fin n) : ((X*U)ᴴ*(X*U)) j j = (r:ℂ)/n := by
    simpa only [conjTranspose_mul,Matrix.mul_assoc,tr] using d j
  have q (i : Fin (n-1)) : QFlat.changeBasis (n:=n) (fun l => promote X (B l)) U i =
      promote (X*U) (B i) := by simp only [promote,QFlat.changeBasis,conjTranspose_mul,Matrix.mul_assoc]
  refine ⟨U,hu,?_⟩
  apply Complex.ofReal_injective
  rw [QFlat.diagMass,sum_comm,ofReal_mul,ofReal_sum]
  simp only [q,flatdiag B c h ha,g,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ofReal_natCast,ofReal_mul,ofReal_pow]
  have z : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n≠0)
  field_simp

end
end QUniform

namespace QUniform
open Matrix Finset Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
variable {n r : ℕ}
lemma lower (B : Fam r (n-1)) (c : ℝ) (p : 0 < c) (h : flat B c)
    (ha : ∀ i,(B i).IsHermitian) (X : Rect r n) (hx : X*Xᴴ=1) :
    c*r^2 ≤ (n:ℝ)*QFlat.diagMass (n:=n) (fun i => promote X (B i)) := by
  let d (j : Fin n) := ∑ i, normSq (X i j)
  have v (j) : (d j:ℂ) = (Xᴴ*X) j j := by
    simp [d,Matrix.mul_apply,ofReal_sum,normSq_eq_conj_mul_self]
  have u (j) : ∑ i, normSq ((promote X (B i)) j j) = c*(d j)^2 := by
    apply Complex.ofReal_injective
    rw [flatdiag B c h ha,ofReal_mul,ofReal_pow,v]
  have e : ∑ j, d j = r := by
    apply Complex.ofReal_injective
    rw [ofReal_sum,ofReal_natCast]
    simp_rw [v]
    change (Xᴴ*X).trace=_
    rw [Matrix.trace_mul_comm,hx];simp
  have t := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℝ)) d
  simp only [one_mul,e,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at t
  rw [QFlat.diagMass,sum_comm]
  simp only [u,← mul_sum]
  rw [mul_left_comm (n:ℝ)]
  exact mul_le_mul_of_nonneg_left t p.le

lemma extremum (hn : 4 ≤ n) (hr : 0 < r) (B : Fam r (n-1)) (c : ℝ) (p : 0 < c)
    (ha : ∀ i,(B i).IsHermitian) (ht : ∀ i,(B i).trace=0)
    (hg : ∀ i j,(B i*B j).trace=if i=j then 1 else 0) (h : flat B c)
    (X : Rect r n) (hx : X*Xᴴ=1)
    (A : Fam n (n-1)) (hA : ∀ i, A i = Xᴴ * B i * X)
    (hm : ∀ U : Mat n, Uᴴ*U=1 → QFlat.diagMass A ≤
      QFlat.diagMass (QFlat.changeBasis A U)) :
    (n:ℝ)*QFlat.diagMass A=c*r^2 ∧
    5*(n:ℝ)*QFlat.diagMass A ≤ ∑ i, ∑ j, (normC (A i) (A j)).re ∧
    ((∑ i, ∑ j, (normC (A i) (A j)).re) = 5*n*QFlat.diagMass A ↔ r=4 ∧ n=6) := by
  have u : A = fun i => promote X (B i) := funext hA
  subst A
  obtain ⟨U,hu,e⟩ := spread (by omega) B c h ha X hx
  have eq := le_antisymm ((mul_le_mul_of_nonneg_left (hm U hu) (Nat.cast_nonneg n)).trans e.le)
    (lower B c p h ha X hx)
  refine ⟨eq,?_⟩
  simp only [prom_cost X hx,mul_assoc (5:ℝ),eq]
  have v := result r (n-1) hr B c p ha ht hg h
  rw [mul_assoc (5:ℝ)] at v
  simpa only [show n-1=5 ↔ n=6 by omega] using v
end
end QUniform

theorem qubit_minimum_diagonal_commutator_energy_spherical_support {n r : ℕ} (hn : 4 ≤ n) (hr : 0 < r)
    (B : Fin (n-1) → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (p : 0 < c)
    (ha : ∀ i, (B i).IsHermitian) (ht : ∀ i, (B i).trace=0)
    (hg : ∀ i j,(B i*B j).trace=if i=j then 1 else 0)
    (h : (∀ x : Matrix (Fin r) Unit ℂ,
      ∑ i, ((x.conjTranspose * B i * x) () ())^2 =
      (c:ℂ)*((x.conjTranspose * x) () ())^2))
    (X : Matrix (Fin r) (Fin n) ℂ) (hx : X*X.conjTranspose=1)
    (A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i, A i = X.conjTranspose * B i * X)
    (hm : ∀ U : Matrix (Fin n) (Fin n) ℂ, U.conjTranspose * U = 1 →
      QFlat.diagMass A ≤ QFlat.diagMass (QFlat.changeBasis A U)) :
    (n:ℝ)*QFlat.diagMass A=c*r^2 ∧
    5*(n:ℝ)*QFlat.diagMass A ≤ (∑ i, ∑ j, ((A i * A j - A j * A i).conjTranspose * (A i * A j - A j * A i)).trace.re) ∧
    ((∑ i, ∑ j, ((A i * A j - A j * A i).conjTranspose * (A i * A j - A j * A i)).trace.re) = 5*n*QFlat.diagMass A ↔ r=4 ∧ n=6) := by
  apply QUniform.extremum hn hr B c p ha ht hg _ X hx A hA hm
  intro x
  simpa only [QUniform.f,Matrix.mul_one] using h x
