import AFTD.Prelude
import AFTD.Kb.Tcs.MatrixRowSubsetCols

/-!
# op_3983_partial_r_two

Topic: combinatorics   Node: 7941fd1b0485

Provenance: formalization of a published result. Source: arXiv:2612.29378 Proof of the Weighted Permanent Conjecture

For any integer n ≥ 2 and prime p > 2, any 2 × n matrix A over a field K of characteristic p satisfying the (2k-1)-column condition for all nonempty row subsets contains a 2 × 2 submatrix with nonzero permanent.
-/

private lemma op_3983_partial_r_two_permanent_fin_two {R : Type*} [CommSemiring R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    M.permanent = M 0 0 * M 1 1 + M 1 0 * M 0 1 := by
  classical
  rw [Matrix.permanent]
  let e0 : Equiv.Perm (Fin 2) := 1
  let e1 : Equiv.Perm (Fin 2) := Equiv.swap (0 : Fin 2) 1
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {e0, e1} by decide]
  have hne : e0 ≠ e1 := by decide
  rw [Finset.sum_pair hne]
  simp [e0, e1]

/-- The r=2 case of OP-3983: a 2-by-n matrix over a field of characteristic p > 2 satisfying the (2k-1)-column condition has a 2-by-2 submatrix with nonzero permanent. -/
theorem op_3983_partial_r_two (n p : ℕ) [Fact (Nat.Prime p)] (hp : 2 < p) (hn : 2 ≤ n)
    (K : Type*) [Field K] [CharP K p]
    (A : Matrix (Fin 2) (Fin n) K)
    (hA : ∀ S : Finset (Fin 2), S.Nonempty → 2 * S.card - 1 ≤ (matrix_row_subset_cols A S).card) :
    ∃ c : Fin 2 → Fin n, Function.Injective c ∧ (A.submatrix id c).permanent ≠ 0 := by
  classical
  let S0 : Finset (Fin n) := matrix_row_subset_cols A {0}
  let S1 : Finset (Fin n) := matrix_row_subset_cols A {1}
  have hS0_mem : ∀ j : Fin n, j ∈ S0 ↔ A 0 j ≠ 0 := by
    intro j
    simp [S0, matrix_row_subset_cols]
  have hS1_mem : ∀ j : Fin n, j ∈ S1 ↔ A 1 j ≠ 0 := by
    intro j
    simp [S1, matrix_row_subset_cols]
  have hS0_card : 1 ≤ S0.card := by
    have h := hA {0} (by simp)
    simpa [S0] using h
  have hS1_card : 1 ≤ S1.card := by
    have h := hA {1} (by simp)
    simpa [S1] using h
  have hU_card : 3 ≤ (S0 ∪ S1).card := by
    have h := hA ({0, 1} : Finset (Fin 2)) (by simp)
    have hUeq : matrix_row_subset_cols A ({0, 1} : Finset (Fin 2)) = S0 ∪ S1 := by
      ext j
      simp [S0, S1, matrix_row_subset_cols, Finset.mem_union]
    rw [hUeq] at h
    simpa using h
  have hS0_nonempty : S0.Nonempty := Finset.one_le_card.mp hS0_card
  have hS1_nonempty : S1.Nonempty := Finset.one_le_card.mp hS1_card
  have mk_pair : ∀ {x y : Fin n}, x ≠ y →
      (A.submatrix id (fun i : Fin 2 => if i = 0 then x else y)).permanent ≠ 0 →
      ∃ c : Fin 2 → Fin n, Function.Injective c ∧ (A.submatrix id c).permanent ≠ 0 := by
    intro x y hxy hperm
    refine ⟨fun i : Fin 2 => if i = 0 then x else y, ?_, hperm⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have perm_pair : ∀ x y : Fin n,
      (A.submatrix id (fun i : Fin 2 => if i = 0 then x else y)).permanent
        = A 0 x * A 1 y + A 1 x * A 0 y := by
    intro x y
    rw [op_3983_partial_r_two_permanent_fin_two]
    simp
  by_cases hsub : S1 ⊆ S0
  · have hunion : S0 ∪ S1 = S0 := by
      ext j
      constructor
      · intro hj
        simp only [Finset.mem_union] at hj
        exact hj.elim id (fun h => hsub h)
      · intro hj
        exact Finset.mem_union_left S1 hj
    have hS0_card3 : 3 ≤ S0.card := by
      simpa [hunion] using hU_card
    rcases hS1_nonempty with ⟨k, hk1⟩
    have hk0 : k ∈ S0 := hsub hk1
    have hS0er_k_card : 2 ≤ (S0.erase k).card := by
      have hc : (S0.erase k).card = S0.card - 1 := Finset.card_erase_of_mem hk0
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hS0er_k_card
    rw [Finset.card_eq_two] at hTcard
    obtain ⟨j0, j1, hj0_ne_j1, hTeq⟩ := hTcard
    have hj0E : j0 ∈ S0.erase k := hTsub (by simp [hTeq])
    have hj1E : j1 ∈ S0.erase k := hTsub (by simp [hTeq])
    have hj0_ne_k : j0 ≠ k := (Finset.mem_erase.mp hj0E).1
    have hj1_ne_k : j1 ≠ k := (Finset.mem_erase.mp hj1E).1
    have hj0S0 : j0 ∈ S0 := (Finset.mem_erase.mp hj0E).2
    have hj1S0 : j1 ∈ S0 := (Finset.mem_erase.mp hj1E).2
    have hA0j0 : A 0 j0 ≠ 0 := (hS0_mem j0).mp hj0S0
    have hA0j1 : A 0 j1 ≠ 0 := (hS0_mem j1).mp hj1S0
    have hA1k : A 1 k ≠ 0 := (hS1_mem k).mp hk1
    by_cases hP1 : A 0 j0 * A 1 j1 + A 1 j0 * A 0 j1 = 0
    · by_cases hP2 : A 0 j1 * A 1 k + A 1 j1 * A 0 k = 0
      · by_cases hP3 : A 0 j0 * A 1 k + A 1 j0 * A 0 k = 0
        · exfalso
          have hident :
              A 0 k * (A 0 j0 * A 1 j1 + A 1 j0 * A 0 j1)
                - A 0 j0 * (A 0 j1 * A 1 k + A 1 j1 * A 0 k)
                - A 0 j1 * (A 0 j0 * A 1 k + A 1 j0 * A 0 k)
              = -(2 * (A 0 j0 * A 0 j1 * A 1 k)) := by ring
          simp only [hP1, hP2, hP3, mul_zero, sub_zero] at hident
          have htwo : 2 * (A 0 j0 * A 0 j1 * A 1 k) = 0 :=
            neg_eq_zero.mp hident.symm
          have h2ne : (2 : K) ≠ 0 := by
            intro h2
            have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp h2
            have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
            omega
          have hXne : A 0 j0 * A 0 j1 * A 1 k ≠ 0 :=
            mul_ne_zero (mul_ne_zero hA0j0 hA0j1) hA1k
          exact (mul_ne_zero h2ne hXne) htwo
        · exact mk_pair hj0_ne_k (by rw [perm_pair]; exact hP3)
      · exact mk_pair hj1_ne_k (by rw [perm_pair]; exact hP2)
    · exact mk_pair hj0_ne_j1 (by rw [perm_pair]; exact hP1)
  · have hnotsub : ∃ k, k ∈ S1 ∧ k ∉ S0 := by
      by_contra h
      apply hsub
      intro j hj
      by_contra hj0
      exact h ⟨j, hj, hj0⟩
    rcases hnotsub with ⟨k, hk1, hk0⟩
    rcases hS0_nonempty with ⟨j, hj0⟩
    have hjk : j ≠ k := by
      intro h
      exact hk0 (h ▸ hj0)
    have hA0k : A 0 k = 0 := by
      by_contra h
      exact hk0 ((hS0_mem k).mpr h)
    have hA0j : A 0 j ≠ 0 := (hS0_mem j).mp hj0
    have hA1k : A 1 k ≠ 0 := (hS1_mem k).mp hk1
    exact mk_pair hjk (by
      rw [perm_pair]
      simp only [hA0k, mul_zero, add_zero]
      exact mul_ne_zero hA0j hA1k)
