import AFTD.Prelude

/-!
# finite_quadrature_rational_kernel_gap

Topic: online_algorithms   Node: 458d23929945

Provenance: helper lemma. OP-3053, proposed here following arXiv:2612.01408 and arXiv:2406.15876. The general large-capacity limit with unknown t-wise activation law is not stated in those papers.

Two finite quadrature rules match all polynomial moments of degree below twice the size of the second rule. For every positive shift, the difference of their averages of u/(u+shift) is exactly a sum of squared nodal products divided by positive denominators.
-/

open Finset Polynomial Filter Topology

theorem finite_quadrature_rational_kernel_gap {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (x w : A → ℝ) (y v : B → ℝ) (hx : ∀ i,0≤ x i) (hy : ∀ j,0≤ y j)
    (mom : ∀ P : Polynomial ℝ, P.natDegree<2*Fintype.card B →
      (∑ i,w i*P.eval (x i))=∑ j,v j*P.eval (y j))
    (shift : ℝ) (hshift : 0<shift) :
    (∑ j,v j*(y j/(y j+shift)))-(∑ i,w i*(x i/(x i+shift)))=
      ∑ i,w i*(shift*(∏ j : B,(x i-y j))^2/((∏ j : B,(-shift-y j))^2*(x i+shift))) := by
  classical
  let D : Polynomial ℝ := ∏ j : B,(X-C (y j))
  let d := D.eval (-shift)
  have Dval (u : ℝ) : D.eval u=∏ j : B,(u-y j) := by simp [D,Polynomial.eval_prod]
  have hd : d≠0 := by
    change D.eval (-shift)≠0
    rw [Dval]; exact prod_ne_zero_iff.mpr (fun j _ => ne_of_lt (by linarith only [hshift,hy j]))
  let N : Polynomial ℝ := X + C (shift/d^2)*D^2
  have root : N.IsRoot (-shift) := by
    change N.eval (-shift)=0
    simp only [N,eval_add,eval_X,eval_mul,eval_C,eval_pow]
    change -shift+shift/d^2*d^2=0
    field_simp <;> ring
  obtain ⟨P,hP⟩ := (Polynomial.dvd_iff_isRoot.mpr root : X-C (-shift) ∣ N)
  have Ddeg : D.natDegree≤ Fintype.card B := by
    calc
      D.natDegree ≤ ∑ j : B,(X-C (y j):Polynomial ℝ).natDegree :=
        Polynomial.natDegree_prod_le (univ:Finset B) (fun j => (X-C (y j):Polynomial ℝ))
      _ ≤ ∑ _j : B,(1:ℕ) := sum_le_sum (fun j _ => natDegree_X_sub_C_le (y j))
      _ = _ := by simp
  have npos := (Fintype.card_pos : 0<Fintype.card B)
  have Ndeg : N.natDegree≤ 2*Fintype.card B := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · rw [natDegree_X]; omega
    · exact (Polynomial.natDegree_mul_le.trans (by
        simp only [natDegree_C,zero_add]
        exact (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ Ddeg)))
  have Pdeg : P.natDegree<2*Fintype.card B := by
    by_cases hz : P=0
    · simp [hz]; omega
    · rw [hP,natDegree_mul (X_sub_C_ne_zero _) hz,natDegree_X_sub_C] at Ndeg
      omega
  have identity (u : ℝ) : (u+shift)*P.eval u=u+shift/d^2*(D.eval u)^2 := by
    have h := congrArg (Polynomial.eval u) hP
    simpa only [N,eval_add,eval_X,eval_mul,eval_C,eval_pow,eval_sub,sub_neg_eq_add] using h.symm
  have gap (u : ℝ) (hu : 0≤ u) : P.eval u-u/(u+shift)=shift*(D.eval u)^2/(d^2*(u+shift)) := by
    have h := identity u
    have hu' : u+shift≠0 := ne_of_gt (by linarith)
    field_simp [hd,hu'] at h ⊢
    linear_combination h
  have exactNode (j : B) : P.eval (y j)=y j/(y j+shift) := by
    have h := gap (y j) (hy j)
    have hz : D.eval (y j)=0 := by
      rw [Dval]; exact prod_eq_zero (mem_univ j) (sub_self _)
    rw [hz,zero_pow (by decide),mul_zero,zero_div] at h
    linarith only [h]
  have hm := mom P Pdeg
  simp_rw [exactNode] at hm
  rw [← hm,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← mul_sub,gap _ (hx i),Dval]
  change _=w i*(shift*(∏ j : B,(x i-y j))^2/((∏ j : B,(-shift-y j))^2*(x i+shift)))
  rw [show d=∏ j : B,(-shift-y j) from Dval _]
