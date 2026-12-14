import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainStiffness

/-!
# spring_chain_dirichlet_embedding

Topic: classical_mechanics   Node: 1f2729b509b4

Provenance: helper lemma. AFTD construction for OP-3551, proposed here from arXiv:2008.01685, Phys. Rev. E 102, 023005 (2020), Sections III–V. That paper recovers perfect free chains from prescribed odd frequency gaps. OP-3551 asks for control of both mass and spring contrast in terms of the maximum permitted gap. Map the perturbed sine recurrence to the physical chain.

Let n be natural, b : ℕ → ℝ positive at indices below 2(n+1), L>0 and v real. Suppose a real sequence x has x_0=x_{2(n+1)}=0, x_1>0 and x_{r+2}+x_r=v b_{r+1}x_{r+1} for every r+2≤2(n+1). With m_i=b_{2i+1} and k_i=L²/b_{2i+2}, the free spring chain satisfies det(spring_chain_stiffness k−(Lv)² diag(m))=0.
-/

theorem spring_chain_dirichlet_embedding (n : ℕ) (b : ℕ → ℝ)
    (hb : ∀ r < 2*(n+1), 0 < b r) (L : ℝ) (hL : 0 < L) (v : ℝ) (x : ℕ → ℝ)
    (h0 : x 0 = 0) (h1 : 0 < x 1) (h2 : x (2*(n+1)) = 0)
    (hx : ∀ r : ℕ, r+2 ≤ 2*(n+1) → x (r+2) + x r = v * b (r+1) * x (r+1)) :
    let m := fun i : Fin (n+1) => b (2*i.val+1)
    let k := fun i : Fin n => L^2/b (2*i.val+2)
    (spring_chain_stiffness k - (L*v)^2 • Matrix.diagonal m).det = 0 := by
  intro m k
  let u := fun i : Fin (n+1) => (-1:ℝ)^i.val * x (2*i.val+1)
  let F := fun i : ℕ => L^2*v*(-1:ℝ)^i*x (2*i)
  have zero : F 0 = 0 := by simp [F,h0]
  have last : F (n+1) = 0 := by simp [F,h2]
  have hu : u ≠ 0 := by
    intro h
    have e := congrFun h 0
    simp [u] at e
    exact h1.ne' e
  have edge (i : Fin n) : k i * (u i.succ-u i.castSucc) = F (i.val+1) := by
    have e := hx (2*i.val+1) (by omega)
    have p := hb (2*i.val+2) (by omega)
    change x (2*i.val+3) + x (2*i.val+1) = v * b (2*i.val+2) * x (2*i.val+2) at e
    simp only [u,k,F,Fin.val_succ,Fin.val_castSucc,pow_succ]
    rw [show 2*(i.val+1) = 2*i.val+2 by omega]
    field_simp
    linear_combination -e
  have vertex (i : Fin (n+1)) : F i.val - F (i.val+1) = (L*v)^2 * (m i*u i) := by
    have e := hx (2*i.val) (by omega)
    unfold m u F
    rw [pow_succ (-1:ℝ),show 2*(i.val+1) = 2*i.val+2 by omega]
    linear_combination L^2 * v * (-1:ℝ)^i.val * e
  have weak (y : Fin (n+1) → ℝ) :
      dotProduct y (Matrix.mulVec (spring_chain_stiffness k) u) =
        dotProduct y ((L*v)^2 • Matrix.mulVec (Matrix.diagonal m) u) := by
    have hdiff (w : Fin (n+1) → ℝ) (i : Fin n) :
        ∑ a : Fin (n+1), w a * (((if a = i.succ then 1 else 0) : ℝ) -
        (if a = i.castSucc then 1 else 0)) = w i.succ - w i.castSucc := by
      simp [mul_sub, Finset.sum_sub_distrib]
    calc
      _ = ∑ i : Fin n, k i * (u i.succ-u i.castSucc) * (y i.succ-y i.castSucc) := by
        simp only [dotProduct, Matrix.mulVec, spring_chain_stiffness, Matrix.of_apply,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm, Finset.sum_congr rfl (fun _ _ => Finset.sum_comm), Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hdiff y i, ← hdiff u i, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      _ = ∑ i : Fin (n+1), (F i.val - F (i.val+1))*y i := by
        simp_rw [edge,mul_sub,sub_mul,Finset.sum_sub_distrib]
        rw [Fin.sum_univ_succ (fun i : Fin (n+1) => F i.val*y i),
          Fin.sum_univ_castSucc (fun i : Fin (n+1) => F (i.val+1)*y i)]
        simp [zero,last]
      _ = _ := by
        simp only [vertex,dotProduct,Pi.smul_apply,smul_eq_mul,Matrix.mulVec_diagonal]
        exact Finset.sum_congr rfl fun _ _ => by ring
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨u,hu,?_⟩
  rw [Matrix.sub_mulVec,sub_eq_zero,Matrix.smul_mulVec]
  funext i
  simpa [dotProduct,Pi.single_apply] using weak (Pi.single i 1)
