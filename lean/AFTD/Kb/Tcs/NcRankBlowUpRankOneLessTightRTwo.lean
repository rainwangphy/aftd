import AFTD.Prelude
import AFTD.Kb.Tcs.MatrixBlowUpRank
import AFTD.Kb.Tcs.NoncommutativeRank

/-!
# nc_rank_blow_up_rank_one_less_tight_r_two

Topic: algebraic_complexity   Node: 05ba2c9ed092

Provenance: original. Related work: Case r = 2 of OP-2318 (tightness of the blow-up size k >= r in arXiv:2611.31963, Theorem 1.1). The witness is the classical 3x3 generic skew-symmetric linear matrix (coefficients E_ij - E_ji of rank 2), whose commutative rank 2 is below its nc-rank 3; arXiv:2611.31963 Section 1 recalls that skew-symmetric rank-two coefficients need k = 2.

For every field F there exist natural numbers a, b, m and a family A : Fin (m + 1) → Matrix (Fin a) (Fin b) F of coefficient matrices (A 0 the constant coefficient, A 1, ..., A m the others) such that every A (i.succ) for i : Fin m has rank at most 2, and the 1st blow-up rank matrix_blow_up_rank F (2 - 1) A (the commutative rank of the linear symbolic matrix) is strictly less than (2 - 1) times the noncommutative rank noncommutative_rank F A. That is, the case r = 2 of the question: with coefficients of rank at most r = 2, the (r - 1)-th blow-up can fail to attain the nc-rank.
-/

theorem nc_rank_blow_up_rank_one_less_tight_r_two (F : Type*) [Field F] :
    ∃ (a b m : ℕ) (A : Fin (m + 1) → Matrix (Fin a) (Fin b) F),
      (∀ i : Fin m, (A i.succ).rank ≤ 2) ∧
      matrix_blow_up_rank F (2 - 1) A < (2 - 1) * noncommutative_rank F A := by
  let A : Fin 3 → Matrix (Fin 3) (Fin 3) F :=
    ![!![0, 0, 0; 0, 0, -1; 0, 1, 0], !![0, 0, 1; 0, 0, 0; -1, 0, 0],
      !![0, -1, 0; 1, 0, 0; 0, 0, 0]]
  refine ⟨3, 3, 2, A, ?_, ?_⟩
  · -- each coefficient factors through Fin 2
    intro i
    fin_cases i
    · have : A 1 = (!![0, 1; 0, 0; -1, 0] : Matrix (Fin 3) (Fin 2) F) *
          (!![1, 0, 0; 0, 0, 1] : Matrix (Fin 2) (Fin 3) F) := by
        ext p q; fin_cases p <;> fin_cases q <;> simp [A]
      show (A 1).rank ≤ 2
      rw [this]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
    · have : A 2 = (!![0, -1; 1, 0; 0, 0] : Matrix (Fin 3) (Fin 2) F) *
          (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) F) := by
        ext p q; fin_cases p <;> fin_cases q <;> simp [A]
      show (A 2).rank ≤ 2
      rw [this]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  · -- the nc-rank is at least 3
    have hnc : 3 ≤ noncommutative_rank F A := by
      unfold noncommutative_rank
      apply le_csInf
      · exact ⟨_, ⊥, ⊥, fun i => by simp, rfl⟩
      rintro k ⟨U, V, hUV, rfl⟩
      have mem : ∀ i, ∀ u ∈ U, (A i).mulVecLin u ∈ V := fun i u hu =>
        hUV i (Submodule.mem_map_of_mem hu)
      -- the map (u, w) ↦ (A0 u + A1 w, A1 u + A2 w) restricted to U × U → V × V
      let h : ↥U × ↥U →ₗ[F] ↥V × ↥V :=
        LinearMap.prod
          ((((A 0).mulVecLin ∘ₗ U.subtype ∘ₗ LinearMap.fst F _ _ +
              (A 1).mulVecLin ∘ₗ U.subtype ∘ₗ LinearMap.snd F _ _)).codRestrict V
            (fun x => V.add_mem (mem 0 _ x.1.2) (mem 1 _ x.2.2)))
          ((((A 1).mulVecLin ∘ₗ U.subtype ∘ₗ LinearMap.fst F _ _ +
              (A 2).mulVecLin ∘ₗ U.subtype ∘ₗ LinearMap.snd F _ _)).codRestrict V
            (fun x => V.add_mem (mem 1 _ x.1.2) (mem 2 _ x.2.2)))
      have hinj : Function.Injective h := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        rintro ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ hx
        have h1 := congrArg (fun z => ((z.1 : ↥V) : Fin 3 → F)) hx
        have h2 := congrArg (fun z => ((z.2 : ↥V) : Fin 3 → F)) hx
        simp only [h, LinearMap.prod_apply,
          LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
          Submodule.coe_subtype, Matrix.mulVecLin_apply, Prod.fst_zero, Prod.snd_zero,
          ZeroMemClass.coe_zero] at h1 h2
        have e := fun j => congrFun h1 j
        have e' := fun j => congrFun h2 j
        simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e e'
        have e0 := e 0; have e1 := e 1; have e2 := e 2
        have e0' := e' 0; have e1' := e' 1; have e2' := e' 2
        simp at e0 e1 e2 e0' e1' e2'
        have hu0 : u = 0 := by
          funext j; fin_cases j
          · simpa using e2'
          · simp; linear_combination e2 + e1'
          · simpa using e1
        have hw0 : w = 0 := by
          funext j; fin_cases j
          · simpa using e1'
          · simp; linear_combination e1 - e0'
          · simpa using e0
        exact Prod.ext (Subtype.ext hu0) (Subtype.ext hw0)
      have := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_prod, Module.finrank_prod] at this
      have hU : Module.finrank F U ≤ 3 := by
        have := Submodule.finrank_le U; simpa using this
      omega
    have hbl : matrix_blow_up_rank F (2 - 1) A ≤ 2 := by
      show matrix_blow_up_rank F 1 A ≤ 2
      unfold matrix_blow_up_rank
      set K := FractionRing (MvPolynomial (Fin 3 × Fin 1 × Fin 1) F)
      set M : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) K := open scoped Kronecker in
        ∑ i : Fin 3, ((A i).map (algebraMap F K)) ⊗ₖ
          (fun u v => algebraMap (MvPolynomial (Fin 3 × Fin 1 × Fin 1) F) K
            (MvPolynomial.X (i, u, v))) with hM
      let x : Fin 3 → K := fun i =>
        algebraMap (MvPolynomial (Fin 3 × Fin 1 × Fin 1) F) K (MvPolynomial.X (i, 0, 0))
      let v : Fin 3 × Fin 1 → K := fun p => x p.1
      have hv : v ∈ LinearMap.ker M.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        funext ⟨p, u⟩
        have hu : u = 0 := Subsingleton.elim _ _
        subst hu
        simp only [hM, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.kroneckerMap, Matrix.of_apply,
          Fintype.sum_prod_type, Fin.sum_univ_three, Matrix.map_apply, v, x]
        fin_cases p <;> simp [A, Fin.sum_univ_one] <;> ring
      have hne : v ≠ 0 := by
        intro h0
        have := congrFun h0 (0, 0)
        simp only [v, x, Pi.zero_apply] at this
        rw [map_eq_zero_iff _ (IsFractionRing.injective _ _)] at this
        exact MvPolynomial.X_ne_zero _ this
      have hker : 0 < Module.finrank K (LinearMap.ker M.mulVecLin) :=
        Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hv⟩, by simpa using hne⟩
      have hsum := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
      rw [Module.finrank_fintype_fun_eq_card] at hsum
      simp only [Fintype.card_prod, Fintype.card_fin] at hsum
      change Module.finrank K (LinearMap.range M.mulVecLin) ≤ 2
      omega
    omega
