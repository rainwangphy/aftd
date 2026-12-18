import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.IsDoublyStochastic
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# rectangle_permutation_rounding_two_by_two_deficit_le_half

Topic: combinatorics   Node: 82195395b326

Provenance: helper lemma. arXiv:2612.02393

For every 2 × 2 doubly stochastic real matrix A, there exists a permutation π of Fin 2 such that for all a, b, c, d : Fin 2 with a ≤ b and c ≤ d, setting I = Finset.Icc a b and J = Finset.Icc c d, the number of elements i ∈ I with π(i) ∈ J is at least m - 1 / 2, where m = ∑ i ∈ I, ∑ j ∈ J, A i j.
-/

open Finset

lemma rectangle_permutation_rounding_two_by_two_d_stoch
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : is_doubly_stochastic A) :
    0 ≤ A 0 0 ∧ A 0 0 ≤ 1 ∧
    A 0 1 = 1 - A 0 0 ∧
    A 1 0 = 1 - A 0 0 ∧
    A 1 1 = A 0 0 := by
  rcases hA with ⟨hpos, hrow, hcol⟩
  have h0 : A 0 0 + A 0 1 = 1 := by
    have := hrow 0
    rw [Fin.sum_univ_two] at this
    exact this
  have h1 : A 0 0 + A 1 0 = 1 := by
    have := hcol 0
    rw [Fin.sum_univ_two] at this
    exact this
  have h2 : A 1 0 + A 1 1 = 1 := by
    have := hrow 1
    rw [Fin.sum_univ_two] at this
    exact this
  have p0 : 0 ≤ A 0 0 := hpos 0 0
  have p01 : 0 ≤ A 0 1 := hpos 0 1
  refine ⟨p0, by linarith, by linarith, by linarith, by linarith⟩

lemma rectangle_permutation_rounding_two_by_two_cases (a b : Fin 2) (h : a ≤ b) :
    (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 1) := by
  fin_cases a <;> fin_cases b
  · left; exact ⟨rfl, rfl⟩
  · right; left; exact ⟨rfl, rfl⟩
  · revert h; decide
  · right; right; exact ⟨rfl, rfl⟩

lemma rectangle_permutation_rounding_two_by_two_icc_0_0 : Finset.Icc (0 : Fin 2) 0 = {0} := rfl
lemma rectangle_permutation_rounding_two_by_two_icc_0_1 : Finset.Icc (0 : Fin 2) 1 = {0, 1} := rfl
lemma rectangle_permutation_rounding_two_by_two_icc_1_1 : Finset.Icc (1 : Fin 2) 1 = {1} := rfl

/-- For n = 2, every 2 × 2 doubly stochastic matrix admits a permutation with deficit at most 1/2 on all intervals. -/
theorem rectangle_permutation_rounding_two_by_two_deficit_le_half
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : is_doubly_stochastic A) :
    ∃ π : Equiv.Perm (Fin 2),
      ∀ (a b : Fin 2), a ≤ b → ∀ (c d : Fin 2), c ≤ d →
        let I := Finset.Icc a b
        let J := Finset.Icc c d
        let m := ∑ i ∈ I, ∑ j ∈ J, A i j
        ((I.filter (fun i => π i ∈ J)).card : ℝ) ≥ m - 1 / 2 := by
  rcases rectangle_permutation_rounding_two_by_two_d_stoch A hA with ⟨_h0, h1, h01, h10, h11⟩
  have hicc :
      Finset.Icc (0 : Fin 2) 0 = {0} ∧
      Finset.Icc (0 : Fin 2) 1 = {0, 1} ∧
      Finset.Icc (1 : Fin 2) 1 = {1} :=
    ⟨rectangle_permutation_rounding_two_by_two_icc_0_0,
     rectangle_permutation_rounding_two_by_two_icc_0_1,
     rectangle_permutation_rounding_two_by_two_icc_1_1⟩
  rcases le_total (1 / 2 : ℝ) (A 0 0) with hhalf | hhalf
  · use 1
    intro a b hab c d hcd I J m
    rcases rectangle_permutation_rounding_two_by_two_cases a b hab with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    rcases rectangle_permutation_rounding_two_by_two_cases c d hcd with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have hc : (I.filter (fun i => (1 : Equiv.Perm (Fin 2)) i ∈ J)).card = 1 := rfl
      rw [hc]; dsimp only [I, J, m]; simp only [hicc.1, sum_singleton, ge_iff_le, Nat.cast_one]; linarith
    · have hc : (I.filter (fun i => (1 : Equiv.Perm (Fin 2)) i ∈ J)).card = 1 := rfl
      rw [hc]; dsimp only [I, J, m]; simp only [hicc.1, hicc.2.1, sum_singleton, sum_insert, mem_singleton, Fin.reduceEq, not_false_eq_true, ge_iff_le, Nat.cast_one]; linarith
    · have hc : (I.filter (fun i => (1 : Equiv.Perm (Fin 2)) i ∈ J)).card = 0 := rfl
      rw [hc]; dsimp only [I, J, m]; simp only [hicc.1, hicc.2.2, sum_singleton, ge_iff_le, Nat.cast_zero]; linarith
    · have hc : (I.filter (fun i => (1 : Equiv.Perm (Fin 2)) i ∈ J)).card = 1 := rfl
      rw [hc]; dsimp only [I, J, m]; simp only [hicc.1, hicc.2.1, sum_singleton, sum_insert, mem_singleton, Fin.reduceEq, not_false_eq_true, ge_iff_le, Nat.cast_one]; linarith
    · have hc : (I.filter (fun i => (1 : Equiv.Perm (Fin 2)) i ∈ J)).card = 2 := rfl
      rw [hc]; dsimp only [I, J, m]; simp only [hicc.2.1, sum_singleton, sum_insert, mem_singleton, Fin.reduceEq, not_false_eq_true, ge_iff_le, Nat.cast_ofNat]; linarith
    · have hc : (I.filter (fun i => (1 : Equiv.Perm (Fin 2)) i ∈ J)).card = 1 := rfl
      rw [hc]; dsimp only [I, J, m]; simp only [hicc.2.1, hicc.2.2, sum_singleton, sum_insert, mem_singleton, Fin.reduceEq, not_false_eq_true, ge_iff_le, Nat.cast_one]; linarith
    · have hc : (I.filter (fun i => (1 : Equiv.Perm (Fin 2)) i ∈ J)).card = 0 := rfl
      rw [hc]; dsimp only [I, J, m]; simp only [hicc.1, hicc.2.2, sum_singleton, ge_iff_le, Nat.cast_zero]; linarith
    · have hc : (I.filter (fun i => (1 : Equiv.Perm (Fin 2)) i ∈ J)).card = 1 := rfl
      rw [hc]; dsimp only [I, J, m]; simp only [hicc.2.1, hicc.2.2, sum_singleton, sum_insert, mem_singleton, Fin.reduceEq, not_false_eq_true, ge_iff_le, Nat.cast_one]; linarith
    · have hc : (I.filter (fun i => (1 : Equiv.Perm (Fin 2)) i ∈ J)).card = 1 := rfl
      rw [hc]; dsimp only [I, J, m]; simp only [hicc.2.2, sum_singleton, ge_iff_le, Nat.cast_one]; linarith
  · use Equiv.swap 0 1
    intro a b hab c d hcd I J m
    rcases rectangle_permutation_rounding_two_by_two_cases a b hab with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    rcases rectangle_permutation_rounding_two_by_two_cases c d hcd with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have hc : (I.filter (fun i => (Equiv.swap (0 : Fin 2) 1) i ∈ J)).card = 0 := rfl
      rw [hc]; dsimp only [I, J, m]; simp only [hicc.1, sum_singleton, ge_iff_le, Nat.cast_zero]; linarith
    · have hc : (I.filter (fun i => (Equiv.swap (0 : Fin 2) 1) i ∈ J)).card = 1 := rfl
      rw [hc]; dsimp only [I, J, m]; simp only [hicc.1, hicc.2.1, sum_singleton, sum_insert, mem_singleton, Fin.reduceEq, not_false_eq_true, ge_iff_le, Nat.cast_one]; linarith
    · have hc : (I.filter (fun i => (Equiv.swap (0 : Fin 2) 1) i ∈ J)).card = 1 := rfl
      rw [hc]; dsimp only [I, J, m]; simp only [hicc.1, hicc.2.2, sum_singleton, ge_iff_le, Nat.cast_one]; linarith
    · have hc : (I.filter (fun i => (Equiv.swap (0 : Fin 2) 1) i ∈ J)).card = 1 := rfl
      rw [hc]; dsimp only [I, J, m]; simp only [hicc.1, hicc.2.1, sum_singleton, sum_insert, mem_singleton, Fin.reduceEq, not_false_eq_true, ge_iff_le, Nat.cast_one]; linarith
    · have hc : (I.filter (fun i => (Equiv.swap (0 : Fin 2) 1) i ∈ J)).card = 2 := rfl
      rw [hc]; dsimp only [I, J, m]; simp only [hicc.2.1, sum_singleton, sum_insert, mem_singleton, Fin.reduceEq, not_false_eq_true, ge_iff_le, Nat.cast_ofNat]; linarith
    · have hc : (I.filter (fun i => (Equiv.swap (0 : Fin 2) 1) i ∈ J)).card = 1 := rfl
      rw [hc]; dsimp only [I, J, m]; simp only [hicc.2.1, hicc.2.2, sum_singleton, sum_insert, mem_singleton, Fin.reduceEq, not_false_eq_true, ge_iff_le, Nat.cast_one]; linarith
    · have hc : (I.filter (fun i => (Equiv.swap (0 : Fin 2) 1) i ∈ J)).card = 1 := rfl
      rw [hc]; dsimp only [I, J, m]; simp only [hicc.1, hicc.2.2, sum_singleton, ge_iff_le, Nat.cast_one]; linarith
    · have hc : (I.filter (fun i => (Equiv.swap (0 : Fin 2) 1) i ∈ J)).card = 1 := rfl
      rw [hc]; dsimp only [I, J, m]; simp only [hicc.2.1, hicc.2.2, sum_singleton, sum_insert, mem_singleton, Fin.reduceEq, not_false_eq_true, ge_iff_le, Nat.cast_one]; linarith
    · have hc : (I.filter (fun i => (Equiv.swap (0 : Fin 2) 1) i ∈ J)).card = 0 := rfl
      rw [hc]; dsimp only [I, J, m]; simp only [hicc.2.2, sum_singleton, ge_iff_le, Nat.cast_zero]; linarith
