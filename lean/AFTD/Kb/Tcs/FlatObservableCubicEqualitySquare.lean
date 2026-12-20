import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableCubicBound
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G

/-!
# flat_observable_cubic_equality_square

Topic: quantum   Node: d1b2e1eb185f

Provenance: original. Related work: OP-4066. Equality case of flat_observable_cubic_bound. Theorem 2 of arXiv:2610.36076 concerns Pauli selections. The incidence bound reviewed in arXiv:1909.07954, Section 1, concerns symplectic polar spaces.

Let r and m be integers with r at least two and m positive. Let A be m traceless Hermitian complex r by r matrices with trace(A i times A j) equal to the Kronecker delta. Suppose that for some real c the sum over i of (xᴴ A i x)² equals c times (xᴴ x)² for every complex column x of length r. If r(r+1)² = m² + 3m(r+1), there is a natural number t with m=(r+1)t and r=t(t+3) such that t+3 is a perfect square.
-/

open scoped Matrix ComplexConjugate
open Finset Matrix
namespace FlatIntegral
noncomputable section
open QUniform
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {c : ℝ} {A : Fam r m}
lemma trace_integer {ι : Type} [DecidableEq ι] [Fintype ι]
    (P : Matrix ι ι ℂ) (hp : P*P=P) :
    ∃ n : ℕ, P.trace = (n:ℂ) := by
  have h : IsIdempotentElem P.toLin' := by
    show P.toLin' * P.toLin' = P.toLin'
    rw [Module.End.mul_eq_comp,← Matrix.toLin'_mul,hp]
  have e := (LinearMap.IsIdempotentElem.isProj_range _ h).trace
  rw [Matrix.trace_toLin'_eq] at e
  exact ⟨_,e⟩

lemma reflection {ι : Type} [DecidableEq ι] [Fintype ι]
    (J : Matrix ι ι ℂ) (hj : J*J=1) :
    ∃ n : ℕ, J.trace + Fintype.card ι = 2*(n:ℂ) := by
  have h : ((2:ℂ)⁻¹ • (J+1))*((2:ℂ)⁻¹ • (J+1)) = (2:ℂ)⁻¹ • (J+1) := by
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,hj,Matrix.mul_one,
      Matrix.one_mul,add_comm 1 J,← two_smul ℂ (J+1),← mul_smul (2:ℂ)⁻¹ (2:ℂ),inv_mul_cancel₀ (by norm_num),one_smul]
  obtain ⟨n,hn⟩ := trace_integer _ h
  rw [trace_smul,trace_add,trace_one,smul_eq_mul] at hn
  exact ⟨n,by rw [← hn]; ring⟩

lemma spectral {ι : Type} [DecidableEq ι] [Fintype ι]
    (X R : Matrix ι ι ℂ) (d s a b : ℂ) (hd : d≠0) (hs : s^2*a=1)
    (hR : R*R=d • R) (hX : X*X=a • (1+R)) (he : X*R=b • R) (hf : R*X=b • R) :
    ∃ n : ℕ, R.trace/d + s*(X.trace-b*(R.trace/d)) + Fintype.card ι = 2*(n:ℂ) := by
  let P := d⁻¹ • R
  let Q := 1-P
  have pp : P*P=P := by
    unfold P
    rw [Matrix.smul_mul,Matrix.mul_smul,hR,← mul_smul d⁻¹ d,inv_mul_cancel₀ hd,one_smul]
  have qp : Q*P=0 := by rw [show Q=1-P from rfl,Matrix.sub_mul,one_mul,pp,sub_self]
  have pq : P*Q=0 := by rw [show Q=1-P from rfl,Matrix.mul_sub,mul_one,pp,sub_self]
  have qq : Q*Q=Q := by rw [show Q=1-P from rfl,Matrix.mul_sub,mul_one,qp,sub_zero]
  have rq : R*Q=0 := by
    rw [show Q=1-P from rfl,Matrix.mul_sub,mul_one,show P=d⁻¹ • R from rfl,
        Matrix.mul_smul,hR,← mul_smul d⁻¹ d,inv_mul_cancel₀ hd,one_smul,sub_self]
  have xp : X*P=b • P := by rw [show P=d⁻¹ • R from rfl,Matrix.mul_smul,he,smul_comm]
  have px : P*X=b • P := by rw [show P=d⁻¹ • R from rfl,Matrix.smul_mul,hf,smul_comm]
  have qx : Q*X=X*Q := by
    unfold Q
    rw [Matrix.sub_mul,Matrix.mul_sub,one_mul,mul_one,xp,px]
  have h1 : (X*Q)*(X*Q)=a • Q := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc X Q X,qx,← Matrix.mul_assoc,
      Matrix.mul_assoc,qq,hX,Matrix.smul_mul,Matrix.add_mul,one_mul,rq,add_zero]
  have h2 : P*(X*Q)=0 := by rw [← Matrix.mul_assoc,px,Matrix.smul_mul,pq,smul_zero]
  have h3 : X*Q*P=0 := by rw [Matrix.mul_assoc,qp,Matrix.mul_zero]
  have hj : (P+s • (X*Q))*(P+s • (X*Q))=1 := by
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,pp,Matrix.mul_smul,h2,
        Matrix.smul_mul,h3,Matrix.smul_mul,Matrix.mul_smul,h1,← mul_smul,← mul_smul,
        ← sq,hs,one_smul,smul_zero,add_zero,zero_add]
    exact add_sub_cancel _ _
  obtain ⟨n,hn⟩ := reflection _ hj
  have tp : P.trace = R.trace/d := by rw [show P=d⁻¹ • R from rfl,
    trace_smul,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rw [trace_add,trace_smul s,smul_eq_mul,show Q=1-P from rfl,Matrix.mul_sub,Matrix.mul_one,xp,
      trace_sub,trace_smul b,smul_eq_mul,tp] at hn
  exact ⟨n,hn⟩
abbrev Big (r m : ℕ) := Matrix (Fin m × Fin r) (Fin m × Fin r) ℂ
def block (B : Fin m → Fin m → Mat r) : Big r m :=
  Matrix.of fun i j => B i.1 j.1 i.2 j.2
def R (A : Fam r m) := block (fun i j => A i * A j)
def X (A : Fam r m) := block (fun i j => A j * A i)
lemma block_mul (B C : Fin m → Fin m → Mat r) (i j : Fin m) (p q : Fin r) :
    (block B * block C) (i,p) (j,q) = (∑ k, B i k * C k j) p q := by
  simp only [block,Matrix.mul_apply,Matrix.of_apply,Fintype.sum_prod_type,Matrix.sum_apply]
lemma block_tr (B : Fin m → Fin m → Mat r) :
    (block B).trace = ∑ i, (B i i).trace := by
  simp only [block,trace,diag_apply,of_apply,Fintype.sum_prod_type]
lemma rel (ha : flat A c) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hz : ∀ i j k, (A k * (A i * A j)).trace = 0) :
    R A * R A = ((c:ℂ)*(r+1)) • R A ∧
    X A * X A = (c:ℂ) • (1+R A) ∧
    X A * R A = ((c:ℂ)-1) • R A ∧
    R A * X A = ((c:ℂ)-1) • R A := by
  refine ⟨?_,?_,?_,?_⟩
  · ext ⟨i,p⟩ ⟨j,q⟩
    have e : ∑ k, A i * A k * (A k * A j) = ((c:ℂ)*(r+1)) • (A i * A j) := by
      simp only [Matrix.mul_assoc,← Matrix.mul_sum]
      simp_rw [← Matrix.mul_assoc (A _) (A _) (A j)]
      rw [← Matrix.sum_mul,size ha ht,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul]
    rw [R,block_mul,e]; rfl
  · ext ⟨i,p⟩ ⟨j,q⟩
    have e : ∑ k, A k * A i * (A j * A k) =
        (c:ℂ) • (A i * A j + (A i * A j).trace • (1 : Mat r)) := by
      have t := channel ha (A i * A j)
      simpa only [QUniform.avg,part,hz,zero_smul,sum_const_zero,add_zero,Matrix.mul_assoc] using t
    rw [X,block_mul,e]
    simp only [R,block,Matrix.smul_apply,Matrix.add_apply,Matrix.one_apply,Matrix.of_apply,
      hg,smul_eq_mul,Prod.mk.injEq]
    split_ifs <;> simp_all only [one_mul,zero_mul,zero_add,add_zero,add_comm,not_true_eq_false,
      and_self,false_and,and_false]
  · ext ⟨i,p⟩ ⟨j,q⟩
    have e : ∑ k, A k * A i * (A k * A j) = ((c:ℂ)-1) • (A i * A j) := by
      simp_rw [← Matrix.mul_assoc _ (A _) (A j)]
      rw [← Matrix.sum_mul,← avg,diff ha ht hg,Matrix.smul_mul]
    rw [X,R,block_mul,e]; rfl
  · ext ⟨i,p⟩ ⟨j,q⟩
    have e : ∑ k, A i * A k * (A j * A k) = ((c:ℂ)-1) • (A i * A j) := by
      simp_rw [Matrix.mul_assoc (A i),← Matrix.mul_assoc (A _) (A j) (A _)]
      rw [← Matrix.mul_sum,← avg,diff ha ht hg,Matrix.mul_smul]
    rw [R,X,block_mul,e]; rfl
lemma params (e : r*(r+1)^2 = m^2 + 3*m*(r+1)) :
    ∃ t : ℕ, m=(r+1)*t ∧ r=t*(t+3) := by
  have d : (r+1) ∣ (2*m+3*(r+1)) := by
    apply (Nat.pow_dvd_pow_iff (by decide : (2:ℕ)≠0)).mp
    refine ⟨4*r+9,?_⟩
    calc
      _ = 4*(m^2+3*m*(r+1))+9*(r+1)^2 := by ring
      _ = _ := by rw [← e]; ring
  have g : r+1 ∣ 2*m := (Nat.dvd_add_iff_left (dvd_mul_left (r+1) 3)).mpr d
  obtain ⟨u,hu⟩ := g
  have eu : 4*r=u^2+6*u := by
    apply mul_left_cancel₀ (show (r+1)^2≠0 by positivity)
    calc
      _ = 4*(r*(r+1)^2) := by ring
      _ = (2*m)^2+6*(2*m)*(r+1) := by rw [e]; ring
      _ = _ := by rw [hu]; ring
  have ud : 2 ∣ u^2 := by omega
  obtain ⟨t,et⟩ := Nat.prime_two.dvd_of_dvd_pow ud
  have em : m=(r+1)*t := by rw [et,mul_left_comm] at hu; omega
  refine ⟨t,em,?_⟩
  rw [et] at eu
  nlinarith

lemma force_square (hr : 2 ≤ r) (hm : 1 ≤ m)
    (ha : flat A c) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hz : ∀ i j k, (A k * (A i * A j)).trace = 0)
    {t : ℕ} (em : m=(r+1)*t) (er : r=t*(t+3)) : IsSquare (t+3) := by
  have rp : (0:ℝ)<r := by exact_mod_cast (show 0 < r by omega)
  have tp : (0:ℝ) < t := by
    have tpos : 0 < t := by
      by_contra! h
      have : t = 0 := by omega
      rw [this,zero_mul] at er
      omega
    exact_mod_cast tpos
  have sc := scale ha ht hg
  have mt : (m:ℝ) = (r+1)*t := by exact_mod_cast em
  have rt : (r:ℝ) = t*(t+3) := by exact_mod_cast er
  have cr : c*r = t := by
    apply mul_left_cancel₀ (show (r:ℝ)+1≠0 by positivity)
    rw [← mt,sc]
    ring
  have ct : ((t:ℝ)+3)*c=1 := by
    apply mul_left_cancel₀ tp.ne'
    rw [← mul_assoc,← rt,mul_comm,cr,mul_one]
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have hd : (c:ℂ)*(r+1)≠0 := by
    have h : c*((r:ℝ)+1)≠0 := left_ne_zero_of_mul (by rw [← sc]; exact mp.ne')
    exact_mod_cast h
  let s := Real.sqrt ((t:ℝ)+3)
  have ss : (s:ℂ)^2*(c:ℂ)=1 := by
    have e : s^2*c = 1 := by rw [show s=Real.sqrt ((t:ℝ)+3) from rfl,Real.sq_sqrt (by positivity),ct]
    exact_mod_cast e
  obtain ⟨rr,xx,xr,rx⟩ := rel ha ht hg hz
  obtain ⟨n,hn⟩ := spectral _ _ _ _ _ _ hd ss rr xx xr rx
  have trR : (R A).trace / ((c:ℂ)*(r+1)) = r := by
    rw [div_eq_iff hd,R,block_tr]
    simp [hg]
    rw [mul_comm (r:ℂ)]
    exact_mod_cast sc
  have trX : (X A).trace = m := by simp [X,block_tr,hg]
  rw [trR,trX,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hn
  have hR : (r:ℝ) + s*(m-(c-1)*r) + (m:ℝ)*r=2*n := by exact_mod_cast hn
  have fact : (m:ℝ)-(c-1)*r = r*(t+1:ℝ) := by rw [mt,sub_mul,cr]; ring
  rw [fact] at hR
  by_contra hs
  have hir := irrational_sqrt_natCast_iff.mpr hs
  apply hir.ne_rational (2*n-(r:ℤ)-(m:ℤ)*r) ((r:ℤ)*(t+1))
  push_cast
  apply (eq_div_iff (by positivity : (r:ℝ)*(t+1) ≠ 0)).mpr
  change s * _ = _
  linarith only [hR]
end
end FlatIntegral
open FlatIntegral

theorem flat_observable_cubic_equality_square {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) {c : ℝ}
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((xᴴ * A i * x) () ())^2 =
      (c:ℂ) * ((xᴴ * x) () ())^2)
    (he : r*(r+1)^2 = m^2 + 3*m*(r+1)) :
    ∃ t : ℕ, m=(r+1)*t ∧ r=t*(t+3) ∧ IsSquare (t+3) := by
  obtain ⟨t,em,er⟩ := params he
  have hz := (flat_observable_cubic_bound hr hm A ha ht hg hf).2.mp he
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f,Matrix.mul_one] using hf x
  exact ⟨t,em,er,force_square hr hm h ht hg hz em er⟩
