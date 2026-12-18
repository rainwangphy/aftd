import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.IsDoublyStochastic
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# rectangle_permutation_rounding_one_by_one

Topic: combinatorics   Node: 10025e51116c

Provenance: helper lemma. arXiv:2612.02393

For every 1 × 1 doubly stochastic real matrix A, there exists a permutation π of Fin 1 such that for all a, b, c, d : Fin 1 with a ≤ b and c ≤ d, setting I = Finset.Icc a b and J = Finset.Icc c d, the number of elements i ∈ I with π(i) ∈ J is at least m, where m = ∑ i ∈ I, ∑ j ∈ J, A i j.
-/

/-- For n = 1, every 1 × 1 doubly stochastic matrix admits a permutation with zero undercounting deficit on all intervals. -/
theorem rectangle_permutation_rounding_one_by_one
    (A : Matrix (Fin 1) (Fin 1) ℝ) (hA : is_doubly_stochastic A) :
    ∃ π : Equiv.Perm (Fin 1),
      ∀ (a b : Fin 1), a ≤ b → ∀ (c d : Fin 1), c ≤ d →
        let I := Finset.Icc a b
        let J := Finset.Icc c d
        let m := ∑ i ∈ I, ∑ j ∈ J, A i j
        ((I.filter (fun i => π i ∈ J)).card : ℝ) ≥ m := by
  refine ⟨Equiv.refl (Fin 1), ?_⟩
  intro a b hab c d hcd
  dsimp only
  have hab' : a = 0 ∧ b = 0 := by
    fin_cases a <;> fin_cases b <;> simp_all
  have hcd' : c = 0 ∧ d = 0 := by
    fin_cases c <;> fin_cases d <;> simp_all
  rcases hab' with ⟨rfl, rfl⟩
  rcases hcd' with ⟨rfl, rfl⟩
  have hI : Finset.Icc (0 : Fin 1) 0 = {0} := by
    ext x
    fin_cases x
    simp
  rw [hI]
  have hA00 : A 0 0 = 1 := by
    simpa using hA.2.1 0
  simp only [Finset.sum_singleton, Finset.filter_singleton]
  simp [hA00]
