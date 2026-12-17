import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440IncidentParitySpace

/-!
# op3440_cut_moment

Topic: graphs   Node: 24543a25dcb9

Provenance: helper lemma. OP-3440, arXiv:2612.14683 Conjecture 1, campaign session 8. Three boundary types in the four-edge cut argument. Expand the product. The terms supported on just one side vanish by even type sizes. For each cross term, write the indicator of equal types as 1 plus the indicators of left zero, right zero and distinct nonzero types, modulo two. The first three sums vanish by the zero means. This identity can be checked on Fin 3.

Two finite families are each partitioned into three types, each type having even size. Each family carries two binary functions whose respective sums vanish. Sum over pairs of identical type the product of the sums across the two families of the first functions and of the second functions. If this sum is nonzero modulo two, some left member and right member have distinct nonzero types.
-/

open Finset in
theorem op3440_cut_moment {L R : Type*} (S : Finset L) (T : Finset R)
    (p : L → Fin 3) (q : R → Fin 3)
    (a b : L → ZMod 2) (c d : R → ZMod 2)
    (le : ∀ i, (∑ x ∈ S, if p x = i then (1 : ZMod 2) else 0) = 0)
    (re : ∀ i, (∑ y ∈ T, if q y = i then (1 : ZMod 2) else 0) = 0)
    (ha : ∑ x ∈ S, a x = 0) (hb : ∑ x ∈ S, b x = 0)
    (hc : ∑ y ∈ T, c y = 0) (hd : ∑ y ∈ T, d y = 0)
    (nz : (∑ x ∈ S, ∑ y ∈ T, if p x = q y then (a x + c y) * (b x + d y) else 0) ≠ 0) :
    ∃ x ∈ S, ∃ y ∈ T, p x ≠ 0 ∧ q y ≠ 0 ∧ p x ≠ q y := by
  classical
  by_cases hwit : ∃ x ∈ S, ∃ y ∈ T, p x ≠ 0 ∧ q y ≠ 0 ∧ p x ≠ q y
  · exact hwit
  · exfalso
    apply nz
    let A : Fin 3 → ZMod 2 := fun i => ∑ x ∈ S, if p x = i then a x else 0
    let B : Fin 3 → ZMod 2 := fun i => ∑ x ∈ S, if p x = i then b x else 0
    let C : Fin 3 → ZMod 2 := fun i => ∑ y ∈ T, if q y = i then c y else 0
    let D : Fin 3 → ZMod 2 := fun i => ∑ y ∈ T, if q y = i then d y else 0

    have fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
      fin_cases k <;> simp

    have hE :
        (∑ x ∈ S, ∑ y ∈ T, if p x = q y then (a x + c y) * (b x + d y) else 0)
        = ∑ i : Fin 3, (A i * D i + B i * C i) := by
      have h_ind (k l : Fin 3) (z : ZMod 2) :
          (if k = l then z else 0)
          = ∑ i : Fin 3, if k = i then (if l = i then z else 0) else 0 := by
        fin_cases k <;> fin_cases l <;> simp
      have hpoint : ∀ (i : Fin 3) (x : L) (y : R),
          (if p x = i then (if q y = i then (a x + c y) * (b x + d y) else 0) else 0)
          = (if p x = i then a x * b x else 0) * (if q y = i then 1 else 0)
            + (if p x = i then a x else 0) * (if q y = i then d y else 0)
            + (if p x = i then b x else 0) * (if q y = i then c y else 0)
            + (if p x = i then 1 else 0) * (if q y = i then c y * d y else 0) := by
        intro i x y
        by_cases hp : p x = i <;> by_cases hq : q y = i <;> simp [hp, hq]
        ring
      have hterm (i : Fin 3) :
          (∑ x ∈ S, ∑ y ∈ T,
            if p x = i then (if q y = i then (a x + c y) * (b x + d y) else 0) else 0)
          = A i * D i + B i * C i := by
        have ht1 : (∑ x ∈ S, ∑ y ∈ T,
            (if p x = i then a x * b x else 0) * (if q y = i then (1 : ZMod 2) else 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          rw [← Finset.mul_sum, re i, mul_zero]
        have ht2 : (∑ x ∈ S, ∑ y ∈ T,
            (if p x = i then a x else 0) * (if q y = i then d y else 0)) = A i * D i := by
          dsimp [A, D]
          rw [← Finset.sum_mul_sum]
        have ht3 : (∑ x ∈ S, ∑ y ∈ T,
            (if p x = i then b x else 0) * (if q y = i then c y else 0)) = B i * C i := by
          dsimp [B, C]
          rw [← Finset.sum_mul_sum]
        have ht4 : (∑ x ∈ S, ∑ y ∈ T,
            (if p x = i then (1 : ZMod 2) else 0) * (if q y = i then c y * d y else 0)) = 0 := by
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul, le i, zero_mul]
        calc
          (∑ x ∈ S, ∑ y ∈ T,
            if p x = i then (if q y = i then (a x + c y) * (b x + d y) else 0) else 0)
              = ∑ x ∈ S, ∑ y ∈ T,
                  ((if p x = i then a x * b x else 0) * (if q y = i then 1 else 0)
                  + (if p x = i then a x else 0) * (if q y = i then d y else 0)
                  + (if p x = i then b x else 0) * (if q y = i then c y else 0)
                  + (if p x = i then 1 else 0) * (if q y = i then c y * d y else 0)) := by
                    apply Finset.sum_congr rfl
                    intro x hx
                    apply Finset.sum_congr rfl
                    intro y hy
                    exact hpoint i x y
          _ = (∑ x ∈ S, ∑ y ∈ T,
                  (if p x = i then a x * b x else 0) * (if q y = i then (1 : ZMod 2) else 0))
              + (∑ x ∈ S, ∑ y ∈ T,
                  (if p x = i then a x else 0) * (if q y = i then d y else 0))
              + (∑ x ∈ S, ∑ y ∈ T,
                  (if p x = i then b x else 0) * (if q y = i then c y else 0))
              + (∑ x ∈ S, ∑ y ∈ T,
                  (if p x = i then (1 : ZMod 2) else 0) * (if q y = i then c y * d y else 0)) := by
                    simp_rw [Finset.sum_add_distrib]
          _ = A i * D i + B i * C i := by
                    rw [ht1, ht2, ht3, ht4]
                    ring
      calc
        (∑ x ∈ S, ∑ y ∈ T, if p x = q y then (a x + c y) * (b x + d y) else 0)
          = ∑ x ∈ S, ∑ y ∈ T, ∑ i : Fin 3,
              (if p x = i then (if q y = i then (a x + c y) * (b x + d y) else 0) else 0) := by
                apply Finset.sum_congr rfl
                intro x hx
                apply Finset.sum_congr rfl
                intro y hy
                exact h_ind (p x) (q y) ((a x + c y) * (b x + d y))
        _ = ∑ x ∈ S, ∑ i : Fin 3, ∑ y ∈ T,
              (if p x = i then (if q y = i then (a x + c y) * (b x + d y) else 0) else 0) := by
                apply Finset.sum_congr rfl
                intro x hx
                rw [Finset.sum_comm]
        _ = ∑ i : Fin 3, ∑ x ∈ S, ∑ y ∈ T,
              (if p x = i then (if q y = i then (a x + c y) * (b x + d y) else 0) else 0) := by
                rw [Finset.sum_comm]
        _ = ∑ i : Fin 3, (A i * D i + B i * C i) := by
                apply Finset.sum_congr rfl
                intro i hi
                exact hterm i

    rw [hE]

    have hA_tot : A 0 + A 1 + A 2 = 0 := by
      rw [← Fin.sum_univ_three]
      dsimp [A]
      rw [Finset.sum_comm]
      calc
        (∑ x ∈ S, ∑ i : Fin 3, if p x = i then a x else 0) = ∑ x ∈ S, a x := by
          apply Finset.sum_congr rfl
          intro x hx
          rcases fin3_cases (p x) with h | h | h <;> simp [h]
        _ = 0 := ha
    have hB_tot : B 0 + B 1 + B 2 = 0 := by
      rw [← Fin.sum_univ_three]
      dsimp [B]
      rw [Finset.sum_comm]
      calc
        (∑ x ∈ S, ∑ i : Fin 3, if p x = i then b x else 0) = ∑ x ∈ S, b x := by
          apply Finset.sum_congr rfl
          intro x hx
          rcases fin3_cases (p x) with h | h | h <;> simp [h]
        _ = 0 := hb
    have hC_tot : C 0 + C 1 + C 2 = 0 := by
      rw [← Fin.sum_univ_three]
      dsimp [C]
      rw [Finset.sum_comm]
      calc
        (∑ y ∈ T, ∑ i : Fin 3, if q y = i then c y else 0) = ∑ y ∈ T, c y := by
          apply Finset.sum_congr rfl
          intro y hy
          rcases fin3_cases (q y) with h | h | h <;> simp [h]
        _ = 0 := hc
    have hD_tot : D 0 + D 1 + D 2 = 0 := by
      rw [← Fin.sum_univ_three]
      dsimp [D]
      rw [Finset.sum_comm]
      calc
        (∑ y ∈ T, ∑ i : Fin 3, if q y = i then d y else 0) = ∑ y ∈ T, d y := by
          apply Finset.sum_congr rfl
          intro y hy
          rcases fin3_cases (q y) with h | h | h <;> simp [h]
        _ = 0 := hd

    have hAzero (i : Fin 3) (hi : ¬ ∃ x ∈ S, p x = i) : A i = 0 := by
      dsimp [A]
      apply Finset.sum_eq_zero
      intro x hx
      have hne : p x ≠ i := fun h => hi ⟨x, hx, h⟩
      simp [hne]
    have hBzero (i : Fin 3) (hi : ¬ ∃ x ∈ S, p x = i) : B i = 0 := by
      dsimp [B]
      apply Finset.sum_eq_zero
      intro x hx
      have hne : p x ≠ i := fun h => hi ⟨x, hx, h⟩
      simp [hne]
    have hCzero (i : Fin 3) (hi : ¬ ∃ y ∈ T, q y = i) : C i = 0 := by
      dsimp [C]
      apply Finset.sum_eq_zero
      intro y hy
      have hne : q y ≠ i := fun h => hi ⟨y, hy, h⟩
      simp [hne]
    have hDzero (i : Fin 3) (hi : ¬ ∃ y ∈ T, q y = i) : D i = 0 := by
      dsimp [D]
      apply Finset.sum_eq_zero
      intro y hy
      have hne : q y ≠ i := fun h => hi ⟨y, hy, h⟩
      simp [hne]

    have hzero_one (hA2 : A 2 = 0) (hB2 : B 2 = 0) (hC2 : C 2 = 0) (hD2 : D 2 = 0) :
        (∑ i : Fin 3, (A i * D i + B i * C i)) = 0 := by
      have hA01 : A 0 + A 1 = 0 := by simpa [hA2] using hA_tot
      have hB01 : B 0 + B 1 = 0 := by simpa [hB2] using hB_tot
      have hC01 : C 0 + C 1 = 0 := by simpa [hC2] using hC_tot
      have hD01 : D 0 + D 1 = 0 := by simpa [hD2] using hD_tot
      have hA0 : A 0 = A 1 := by
        calc A 0 = -A 1 := eq_neg_of_add_eq_zero_left hA01
          _ = A 1 := by simp
      have hB0 : B 0 = B 1 := by
        calc B 0 = -B 1 := eq_neg_of_add_eq_zero_left hB01
          _ = B 1 := by simp
      have hC0 : C 0 = C 1 := by
        calc C 0 = -C 1 := eq_neg_of_add_eq_zero_left hC01
          _ = C 1 := by simp
      have hD0 : D 0 = D 1 := by
        calc D 0 = -D 1 := eq_neg_of_add_eq_zero_left hD01
          _ = D 1 := by simp
      rw [Fin.sum_univ_three, hA0, hB0, hC0, hD0, hA2, hB2, hC2, hD2]
      simp only [zero_mul, add_zero]
      exact CharTwo.add_self_eq_zero (A 1 * D 1 + B 1 * C 1)

    have hzero_two (hA1 : A 1 = 0) (hB1 : B 1 = 0) (hC1 : C 1 = 0) (hD1 : D 1 = 0) :
        (∑ i : Fin 3, (A i * D i + B i * C i)) = 0 := by
      have hA02 : A 0 + A 2 = 0 := by simpa [hA1] using hA_tot
      have hB02 : B 0 + B 2 = 0 := by simpa [hB1] using hB_tot
      have hC02 : C 0 + C 2 = 0 := by simpa [hC1] using hC_tot
      have hD02 : D 0 + D 2 = 0 := by simpa [hD1] using hD_tot
      have hA0 : A 0 = A 2 := by
        calc A 0 = -A 2 := eq_neg_of_add_eq_zero_left hA02
          _ = A 2 := by simp
      have hB0 : B 0 = B 2 := by
        calc B 0 = -B 2 := eq_neg_of_add_eq_zero_left hB02
          _ = B 2 := by simp
      have hC0 : C 0 = C 2 := by
        calc C 0 = -C 2 := eq_neg_of_add_eq_zero_left hC02
          _ = C 2 := by simp
      have hD0 : D 0 = D 2 := by
        calc D 0 = -D 2 := eq_neg_of_add_eq_zero_left hD02
          _ = D 2 := by simp
      rw [Fin.sum_univ_three, hA0, hB0, hC0, hD0, hA1, hB1, hC1, hD1]
      simp only [zero_mul, add_zero]
      exact CharTwo.add_self_eq_zero (A 2 * D 2 + B 2 * C 2)

    have hzero_S_zero (hp0 : ∀ x ∈ S, p x = 0) :
        (∑ i : Fin 3, (A i * D i + B i * C i)) = 0 := by
      have hno1 : ¬ ∃ x ∈ S, p x = (1 : Fin 3) := by
        rintro ⟨x, hx, hpx⟩
        have h0 := hp0 x hx
        rw [hpx] at h0
        exact absurd h0 (by decide)
      have hno2 : ¬ ∃ x ∈ S, p x = (2 : Fin 3) := by
        rintro ⟨x, hx, hpx⟩
        have h0 := hp0 x hx
        rw [hpx] at h0
        exact absurd h0 (by decide)
      have hA1 := hAzero 1 hno1
      have hA2 := hAzero 2 hno2
      have hB1 := hBzero 1 hno1
      have hB2 := hBzero 2 hno2
      have hA0 : A 0 = 0 := by simpa [hA1, hA2] using hA_tot
      have hB0 : B 0 = 0 := by simpa [hB1, hB2] using hB_tot
      apply Finset.sum_eq_zero
      intro i hi
      fin_cases i <;> simp [hA0, hA1, hA2, hB0, hB1, hB2]

    have hzero_T_zero (hq0 : ∀ y ∈ T, q y = 0) :
        (∑ i : Fin 3, (A i * D i + B i * C i)) = 0 := by
      have hno1 : ¬ ∃ y ∈ T, q y = (1 : Fin 3) := by
        rintro ⟨y, hy, hqy⟩
        have h0 := hq0 y hy
        rw [hqy] at h0
        exact absurd h0 (by decide)
      have hno2 : ¬ ∃ y ∈ T, q y = (2 : Fin 3) := by
        rintro ⟨y, hy, hqy⟩
        have h0 := hq0 y hy
        rw [hqy] at h0
        exact absurd h0 (by decide)
      have hC1 := hCzero 1 hno1
      have hC2 := hCzero 2 hno2
      have hD1 := hDzero 1 hno1
      have hD2 := hDzero 2 hno2
      have hC0 : C 0 = 0 := by simpa [hC1, hC2] using hC_tot
      have hD0 : D 0 = 0 := by simpa [hD1, hD2] using hD_tot
      apply Finset.sum_eq_zero
      intro i hi
      fin_cases i <;> simp [hC0, hC1, hC2, hD0, hD1, hD2]

    have hno : ∀ x ∈ S, ∀ y ∈ T, p x ≠ 0 → q y ≠ 0 → p x = q y := by
      intro x hx y hy hp hq
      by_contra hne
      exact hwit ⟨x, hx, y, hy, hp, hq, hne⟩

    by_cases hS_nz : ∃ x ∈ S, p x ≠ (0 : Fin 3)
    · by_cases hS1 : ∃ x ∈ S, p x = (1 : Fin 3)
      · have hT2_no : ¬ ∃ y ∈ T, q y = (2 : Fin 3) := by
          rintro ⟨y, hy, hq2⟩
          rcases hS1 with ⟨x, hx, hp1⟩
          exact hwit ⟨x, hx, y, hy, by simp [hp1], by simp [hq2], by simp [hp1, hq2]⟩
        by_cases hT_nz : ∃ y ∈ T, q y ≠ (0 : Fin 3)
        · have hT1 : ∃ y ∈ T, q y = (1 : Fin 3) := by
            rcases hT_nz with ⟨y, hy, hqy⟩
            have hq2 : q y ≠ (2 : Fin 3) := fun h => hT2_no ⟨y, hy, h⟩
            refine ⟨y, hy, ?_⟩
            rcases fin3_cases (q y) with h | h | h <;> simp_all
          have hS2_no : ¬ ∃ x ∈ S, p x = (2 : Fin 3) := by
            rintro ⟨x, hx, hp2⟩
            rcases hT1 with ⟨y, hy, hq1⟩
            exact hwit ⟨x, hx, y, hy, by simp [hp2], by simp [hq1], by simp [hp2, hq1]⟩
          exact hzero_one (hAzero 2 hS2_no) (hBzero 2 hS2_no)
            (hCzero 2 hT2_no) (hDzero 2 hT2_no)
        · have hq0 : ∀ y ∈ T, q y = 0 := by
            intro y hy
            by_contra hne
            exact hT_nz ⟨y, hy, hne⟩
          exact hzero_T_zero hq0
      · have hS2 : ∃ x ∈ S, p x = (2 : Fin 3) := by
          rcases hS_nz with ⟨x, hx, hpx⟩
          have hpx1 : p x ≠ (1 : Fin 3) := fun h => hS1 ⟨x, hx, h⟩
          refine ⟨x, hx, ?_⟩
          rcases fin3_cases (p x) with h | h | h <;> simp_all
        have hT1_no : ¬ ∃ y ∈ T, q y = (1 : Fin 3) := by
          rintro ⟨y, hy, hq1⟩
          rcases hS2 with ⟨x, hx, hp2⟩
          exact hwit ⟨x, hx, y, hy, by simp [hp2], by simp [hq1], by simp [hp2, hq1]⟩
        by_cases hT_nz : ∃ y ∈ T, q y ≠ (0 : Fin 3)
        · have hT2 : ∃ y ∈ T, q y = (2 : Fin 3) := by
            rcases hT_nz with ⟨y, hy, hqy⟩
            have hq1 : q y ≠ (1 : Fin 3) := fun h => hT1_no ⟨y, hy, h⟩
            refine ⟨y, hy, ?_⟩
            rcases fin3_cases (q y) with h | h | h <;> simp_all
          have hS1_no : ¬ ∃ x ∈ S, p x = (1 : Fin 3) := hS1
          exact hzero_two (hAzero 1 hS1_no) (hBzero 1 hS1_no)
            (hCzero 1 hT1_no) (hDzero 1 hT1_no)
        · have hq0 : ∀ y ∈ T, q y = 0 := by
            intro y hy
            by_contra hne
            exact hT_nz ⟨y, hy, hne⟩
          exact hzero_T_zero hq0
    · have hp0 : ∀ x ∈ S, p x = 0 := by
        intro x hx
        by_contra hne
        exact hS_nz ⟨x, hx, hne⟩
      exact hzero_S_zero hp0
