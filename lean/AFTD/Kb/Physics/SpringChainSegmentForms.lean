import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainQuadraticGapLower
import AFTD.Kb.GameTheoryEconomics.Strict

/-!
# spring_chain_segment_forms

Topic: classical_mechanics   Node: 1046b7e14f7d

Provenance: helper lemma. AFTD helper for the construction of a separated reference in OP-3551 on arXiv:2008.01685, Sections III–V.

For any real tridiagonal matrix A with zero diagonal and strictly positive bonds on 0,…,N, there is an orthonormal eigenbasis with the following property. If every eigenvalue lies outside (x,y) with x≤y then the form of (A−xI)(A−yI) is nonnegative. It is strictly positive on nonzero vectors vanishing at the last two sites. The formal hypothesis uses the equivalent sign condition (λ−x)(λ−y)≥0, which also permits the reversed ordering.
-/

namespace CradleSegment
open Finset
noncomputable section
abbrev Idx (N : ℕ) := Fin (N+1)

structure Chain (N : ℕ) (b : Seq) : Prop where
  z : b 0 = 0
  e : b (N+1) = 0
  p : ∀ i, 0 < i → i ≤ N → 0 < b i

def tri (N : ℕ) (b : Seq) : Matrix (Idx N) (Idx N) ℝ :=
  Matrix.of fun i j =>
    (if i.val=j.val+1 then b i.val else 0)+(if j.val=i.val+1 then b j.val else 0)

structure Frame (N : ℕ) (b : Seq) where
  L : Idx N → ℝ
  U : Idx N → Seq
  eig : ∀ j i, i ≤ N → act b (U j) i = L j * U j i
  rows : ∀ i j : Idx N, (∑ l, U l i.val * U l j.val) = if i=j then 1 else 0
  cols : ∀ i j : Idx N, (∑ l : Idx N, U i l.val * U j l.val) = if i=j then 1 else 0

variable {N : ℕ} {b : Seq}

theorem tri_sym (N b) : (tri N b).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply,tri,add_comm]

theorem av (c : Chain N b) (u : Seq) (i : Idx N) :
    (tri N b).mulVec (fun j => u j.val) i = act b u i.val := by
  simp only [Matrix.mulVec,dotProduct,tri,Matrix.of_apply,add_mul,sum_add_distrib,act]
  congr 1
  · by_cases z : i.val=0
    · simp [z,c.z]
    let t : Idx N := ⟨i.val-1,by omega⟩
    rw [sum_eq_single t,if_pos (show i.val=t.val+1 by dsimp [t];omega)]
    · intro j _ h
      rw [if_neg (by intro e;apply h;ext;dsimp [t];omega),zero_mul]
    · simp
  · by_cases y : i.val=N
    · have s (j : Idx N) : j.val ≠ N+1 := by omega
      simp [y,s,c.e]
    let t : Idx N := ⟨i.val+1,by omega⟩
    rw [sum_eq_single t,if_pos (show t.val=i.val+1 from rfl)]
    · intro j _ h
      rw [if_neg (by intro e;apply h;exact Fin.ext e),zero_mul]
    · simp

theorem build (c : Chain N b) : Nonempty (Frame N b) := by
  let h := tri_sym N b
  let E := h.eigenvectorUnitary
  let u := fun (j : Idx N) (i : ℕ) => if p : i ≤ N then E.val ⟨i,by omega⟩ j else 0
  have t (j i : Idx N) : u j i.val = E.val i j := dif_pos (Nat.le_of_lt_succ i.isLt)
  refine ⟨h.eigenvalues,u,?_,?_,?_⟩
  · intro j i hi
    let s : Idx N := ⟨i,by omega⟩
    change act b (u j) s.val = h.eigenvalues j * u j s.val
    rw [←av c _ s]
    simp_rw [t]
    exact congrFun (h.mulVec_eigenvectorBasis j) s
  · intro i j
    simp_rw [t]
    have f := congrArg (fun A : Matrix _ _ ℝ => A i j) (Unitary.coe_mul_star_self E)
    simpa only [Matrix.mul_apply,Unitary.coe_star,Matrix.star_apply,star_trivial,Matrix.one_apply] using f
  · intro i j
    simp_rw [t]
    have f := congrArg (fun A : Matrix _ _ ℝ => A i j) (Unitary.coe_star_mul_self E)
    simpa only [Matrix.mul_apply,Unitary.coe_star,Matrix.star_apply,star_trivial,Matrix.one_apply] using f

def T (V : Frame N b) (u : Seq) (j : Idx N) := ∑ i : Idx N, V.U j i.val * u i.val

theorem recon (V : Frame N b) (u : Seq) (i) (l : i ≤ N) :
    (∑ j, V.U j i * T V u j) = u i := by
  unfold T;simp_rw [mul_sum,←mul_assoc]
  rw [sum_comm]
  let s : Idx N := ⟨i,by omega⟩
  have e (j : Idx N) : (∑ k, V.U k i * V.U k j.val) = if s=j then 1 else 0 := V.rows s j
  simp_rw [←sum_mul,e]
  simp [s]

theorem proj (c : Chain N b) (V : Frame N b) (u : Seq) (j : Idx N) :
    T V (act b u) j = V.L j * T V u j := by
  unfold T
  have he (i : Idx N) : V.L j * V.U j i.val = act b (V.U j) i.val :=
    (V.eig j _ (by omega)).symm
  rw [mul_sum]
  simp_rw [←mul_assoc,he,←av c _ _,Matrix.mulVec,dotProduct,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  have eq : tri N b i k = tri N b k i := by simp [tri,add_comm]
  rw [eq];ring

theorem kernel (c : Chain N b) (V : Frame N b) (u : Seq) (x : ℝ)
    (z : ∀ j, (V.L j-x)*T V u j = 0) (i) (l : i ≤ N) :
    act b u i = x*u i := by
  rw [←recon V (act b u) i l,←recon V u i l,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [proj c]
  linear_combination V.U j i*z j

theorem shift_T (c : Chain N b) (V : Frame N b) (u : Seq) (x : ℝ) (j) :
    T V (fun i => act b u i - x*u i) j = (V.L j-x)*T V u j := by
  rw [sub_mul,←proj c]
  unfold T;rw [mul_sum (a:=x),←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem dual (V : Frame N b) (u v : Seq) :
    (∑ i ∈ range (N+1), u i*v i) = ∑ j, T V u j * T V v j := by
  rw [←Fin.sum_univ_eq_sum_range (fun i => u i*v i) (N+1)]
  have h (i : Idx N) : u i.val = ∑ j, V.U j i.val*T V u j := (recon V u _ (by omega)).symm
  simp_rw [h,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  unfold T
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem vanish_r (c : Chain N b) (u : Seq) (x : ℝ) (e : ∀ i, i ≤ N → act b u i=x*u i)
    (z : u N=0) (i) (l : i ≤ N) : u i=0 := by
  have q (d : ℕ) : ∀ j, j ≤ N → N ≤ j+d → u j=0 := by
    induction d with
    | zero =>
      intro j l h
      rw [show j=N by omega,z]
    | succ d ih =>
      intro j l h
      by_cases r : j=N
      · rw [r,z]
      have a := e (j+1) (by omega)
      rw [act,Nat.add_sub_cancel,ih (j+1) (by omega) (by omega),mul_zero] at a
      have s : b (j+1+1)*u (j+1+1)=0 := by
        by_cases p : j+1=N
        · rw [p,c.e,zero_mul]
        rw [ih _ (by omega) (by omega),mul_zero]
      rw [s,add_zero] at a
      exact (mul_eq_zero.mp a).resolve_left (c.p _ (by omega) (by omega)).ne'
  exact q N i l (by omega)

theorem forms (c : Chain N b) (V : Frame N b) (x y : ℝ)
    (adj : ∀ j, 0 ≤ (V.L j-x)*(V.L j-y)) :
    (∀ w, 0 ≤ form N b x y w) ∧ strict N b x y := by
  have a (w : Seq) : form N b x y w =
      ∑ j, (V.L j-x)*(V.L j-y)*(T V w j)^2 := by
    rw [form,dual V (fun i => act b w i-x*w i) (fun i => act b w i-y*w i)]
    refine sum_congr rfl fun j _ => ?_
    rw [shift_T c,shift_T c];ring
  have p (w : Seq) j (_ : j ∈ (univ : Finset (Idx N))) :=
    mul_nonneg (adj j) (sq_nonneg (T V w j))
  have f (w) : 0 ≤ form N b x y w := by rw [a];exact sum_nonneg (p w)
  refine ⟨f,?_⟩
  intro w nz left right
  by_contra! q
  have z := le_antisymm q (f w)
  rw [a,sum_eq_zero_iff_of_nonneg (p w)] at z
  let u := fun i => act b w i-x*w i
  have e (j) : (V.L j-y)*T V u j = 0 := by
    unfold u;rw [shift_T c]
    simpa only [pow_two,mul_eq_zero,or_self,or_assoc,or_left_comm,or_comm] using z j (mem_univ _)
  have n0 : u N=0 := by simp [u,act,left,right,c.e]
  have k := vanish_r c u y (kernel c V u y e) n0
  have v := vanish_r c w x (fun i h => sub_eq_zero.mp (k i h)) right
  obtain ⟨i,l,o⟩ := nz
  exact o (v i (by omega))
end
end CradleSegment

theorem spring_chain_segment_forms {N : ℕ} {b : ℕ → ℝ} (c : CradleSegment.Chain N b) :
    ∃ V : CradleSegment.Frame N b, ∀ x y : ℝ, (∀ j, 0 ≤ (V.L j-x)*(V.L j-y)) →
      (∀ w, 0 ≤ CradleSegment.form N b x y w) ∧ CradleSegment.strict N b x y := by
  obtain ⟨V⟩ := CradleSegment.build c
  exact ⟨V,CradleSegment.forms c V⟩
