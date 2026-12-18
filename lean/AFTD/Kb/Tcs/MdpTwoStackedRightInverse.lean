import AFTD.Prelude

/-!
# mdp_two_stacked_right_inverse

Topic: information   Node: 64c44b81e995

Provenance: helper lemma. arXiv:2612.26570, Theorem V.3. Supporting step in the two-row maximum distance profile construction.

Let A,B be 2 by n matrices over a field whose four stacked rows are independent. The polynomial matrix G=A+BD has a right inverse, both row degrees are one and the rows of B are independent.
-/

theorem mdp_two_stacked_right_inverse {K : Type*} [Field K] {n : ℕ}
    (A B : Matrix (Fin 2) (Fin n) K)
    (h : LinearIndependent K
      (Matrix.of fun (i : Fin 4) (j : Fin n) => ![A 0 j,A 1 j,B 0 j,B 1 j] i).row) :
    let G : Matrix (Fin 2) (Fin n) (Polynomial K) := Matrix.of fun i j =>
      Polynomial.C (A i j) + Polynomial.C (B i j) * Polynomial.X
    (∃ R : Matrix (Fin n) (Fin 2) (Polynomial K), G * R = 1) ∧
    (∀ i, Finset.univ.sup (fun j => (G i j).natDegree) = 1) ∧ LinearIndependent K B.row := by
  intro G
  let S : Matrix (Fin 4) (Fin n) K :=
    Matrix.of fun i j => ![A 0 j,A 1 j,B 0 j,B 1 j] i
  change LinearIndependent K S.row at h
  have hb : LinearIndependent K B.row := by
    have f : B.row = S.row ∘ ![(2 : Fin 4),3] := by
      funext i
      fin_cases i <;> rfl
    rw [f]
    exact h.comp _ (by intro i j e; fin_cases i <;> fin_cases j <;> first | rfl | contradiction)
  have onto : Function.Surjective S.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi]
    exact h.rank_matrix
  obtain ⟨R,hR⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (show Function.Surjective S.mulVec from onto)
  let r : Matrix (Fin n) (Fin 2) K := Matrix.of fun i j => R i (Fin.castLE (by decide : 2 ≤ 4) j)
  have rA (i j : Fin 2) : (∑ l, A i l * r l j) = if i=j then 1 else 0 := by
    have t := congrFun (congrFun hR (Fin.castLE (by decide : 2 ≤ 4) i))
      (Fin.castLE (by decide : 2 ≤ 4) j)
    fin_cases i <;> fin_cases j <;> simpa [S,r,Matrix.mul_apply,Matrix.one_apply] using t
  have rB (i j : Fin 2) : (∑ l, B i l * r l j) = 0 := by
    have t := congrFun (congrFun hR (![(2 : Fin 4),3] i)) (Fin.castLE (by decide : 2 ≤ 4) j)
    fin_cases i <;> fin_cases j <;> simpa [S,r,Matrix.mul_apply,Matrix.one_apply] using t
  refine ⟨⟨Matrix.of fun i j => Polynomial.C (r i j),?_⟩,?_,hb⟩
  · apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    calc
      _ = Polynomial.C (∑ l, A i l * r l j) +
          Polynomial.C (∑ l, B i l * r l j) * Polynomial.X := by
        simp only [map_sum,Finset.sum_mul,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro l _
        simp only [G,Matrix.of_apply,map_mul]
        ring
      _ = _ := by rw [rA,rB]; split <;> simp
  · intro i
    apply le_antisymm
    · apply Finset.sup_le
      intro j _
      simp only [G, Matrix.of_apply, Polynomial.natDegree_C_add]
      simpa using Polynomial.natDegree_mul_le (p:=Polynomial.C (B i j)) (q:=Polynomial.X)
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (hb.ne_zero i)
    change B i j ≠ 0 at hj
    exact le_trans (show 1 ≤ (G i j).natDegree by
      simp [G,Polynomial.natDegree_C_mul_X _ hj]) (Finset.le_sup (f:=fun l => (G i l).natDegree)
        (Finset.mem_univ j))
