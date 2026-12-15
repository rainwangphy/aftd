import AFTD.Prelude
import AFTD.Kb.Physics.CradleDyadicPolynomialStability

/-!
# not_cradle_signed_kernel_stability

Topic: classical_mechanics   Node: 2f113864c5ab

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

The signed perturbation assertion for finite-grid orthogonal polynomials fails for an arbitrary vector representing evaluation at zero on lower-degree polynomials. Both signed sums and both quadratic errors can satisfy the stated bounds while no admissible normalized polynomial has the required squared norm.
-/

open Polynomial CradleScale Finset

theorem not_cradle_signed_kernel_stability : ¬ (∀ {n d : ℕ} {x w z h K : Fin (n+1) → ℝ}
    {p : Polynomial ℝ} {a e : ℝ}
    (pw : ∀ i, 0 ≤ w i) (ph : ∀ i, 0 ≤ h i)
    (lo : ∀ i, w i ≤ 2*z i) (sq : ∀ i, (w i-z i)^2 ≤ w i*h i)
    (dp : p.natDegree ≤ d) (p0 : p.eval 0 = 1) (op : CradleScale.ort x w p d)
    (ker : ∀ f : Polynomial ℝ, f.natDegree < d →
      (∑ i, w i*f.eval (x i)*K i) = f.eval 0)
    (pa : 0 < a) (ep : CradleScale.E w (CradleScale.ev x p) = a)
    (pe : 0 ≤ e) (se : e ≤ 1/100)
    (hp : CradleScale.E h (CradleScale.ev x p) ≤ e*a)
    (hk : a*CradleScale.E h K ≤ e)
    (sp : |∑ i, (w i-z i)*p.eval (x i)^2| ≤ e*a)
    (sk : |∑ i, (w i-z i)*p.eval (x i)*K i| ≤ e),
    ∃ q : Polynomial ℝ, q.eval 0 = 1 ∧ q.natDegree ≤ d ∧ CradleScale.ort x z q d ∧
      a ≤ (1+40*e)*CradleScale.E z (CradleScale.ev x q) ∧
      CradleScale.E z (CradleScale.ev x q) ≤ (1+40*e)*a) := by
  intro h
  let x : Fin (2+1) → ℝ := ![0,1,2]
  let w : Fin (2+1) → ℝ := fun _ => 1
  let z : Fin (2+1) → ℝ := ![101/100,1,99/100]
  let H : Fin (2+1) → ℝ := ![1/10000,0,1/10000]
  let K : Fin (2+1) → ℝ := ![0,1,0]
  let p : ℝ[X] := 1-X
  have op : CradleScale.ort x w p 1 := by
    intro f hf
    rw [eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp hf)]
    norm_num [proj,Fin.sum_univ_succ,w,p,x]
  have k (f : ℝ[X]) (hf : f.natDegree < 1) :
      (∑ i, w i*f.eval (x i)*K i) = f.eval 0 := by
    rw [eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp hf)]
    norm_num [Fin.sum_univ_succ,w,x,K]
  obtain ⟨q,hq,dq,oq,_,u⟩ := h (n:=2) (x:=x) (w:=w) (z:=z) (h:=H) (K:=K) (p:=p)
    (d:=1) (a:=2) (e:=1/10000) (by simp [w])
    (by intro i;fin_cases i <;> norm_num [H])
    (by intro i;fin_cases i <;> norm_num [w,z])
    (by intro i;fin_cases i <;> norm_num [w,z,H])
    (natDegree_sub_le _ _ |>.trans (by simp)) (by simp [p]) op k
    (by norm_num) (by norm_num [E,ev,w,x,p,Fin.sum_univ_succ])
    (by norm_num) (by norm_num)
    (by norm_num [E,ev,H,x,p,Fin.sum_univ_succ])
    (by norm_num [E,H,K,Fin.sum_univ_succ])
    (by norm_num [w,z,x,p,Fin.sum_univ_succ])
    (by norm_num [w,z,x,p,K,Fin.sum_univ_succ])
  have a := oq 1 (by simp)
  obtain ⟨l,r,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one dq
  norm_num [proj,x,z,Fin.sum_univ_succ] at a hq
  norm_num [E,ev,x,z,Fin.sum_univ_succ,show r=1 by linarith,show l= -150/149 by linarith] at u
