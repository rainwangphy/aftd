import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# rectangle_permutation_rounding_permutation_matrix

Topic: combinatorics   Node: 926d38d9a321

Provenance: helper lemma. arXiv:2612.02393

For every natural number n and every permutation σ of Fin n, setting A to be the permutation matrix of σ with real entries, there exists a permutation π of Fin n such that for all a, b, c, d : Fin n with a ≤ b and c ≤ d, setting I = Finset.Icc a b and J = Finset.Icc c d, the number of elements i ∈ I with π(i) ∈ J equals m, where m = ∑ i ∈ I, ∑ j ∈ J, A i j.
-/

/-- When A is a permutation matrix, taking π to be the same permutation gives exact mass equality on every rectangle. -/
theorem rectangle_permutation_rounding_permutation_matrix
    {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃ π : Equiv.Perm (Fin n),
      ∀ (a b : Fin n), a ≤ b → ∀ (c d : Fin n), c ≤ d →
        let I := Finset.Icc a b
        let J := Finset.Icc c d
        let A := σ.permMatrix ℝ
        let m := ∑ i ∈ I, ∑ j ∈ J, A i j
        ((I.filter (fun i => π i ∈ J)).card : ℝ) = m := by
  refine ⟨σ, ?_⟩
  intro a b hab c d hcd
  dsimp only
  let I := Finset.Icc a b
  let J := Finset.Icc c d
  have hinner : ∀ i : Fin n,
      (∑ j ∈ J, σ.permMatrix ℝ i j) = if σ i ∈ J then (1 : ℝ) else 0 := by
    intro i
    by_cases h : σ i ∈ J
    · rw [Finset.sum_eq_single (σ i)]
      · simp [h]
      · intro j hj hji
        simp [hji.symm]
      · intro hnot
        exact absurd h hnot
    · rw [Finset.sum_eq_zero]
      · simp [h]
      · intro j hj
        have hne : σ i ≠ j := by
          intro heq
          exact h (heq ▸ hj)
        simp [hne]
  calc
    ((I.filter (fun i => σ i ∈ J)).card : ℝ)
        = ∑ i ∈ I, if σ i ∈ J then (1 : ℝ) else 0 := by
            rw [Finset.sum_boole]
    _ = ∑ i ∈ I, ∑ j ∈ J, σ.permMatrix ℝ i j := by
            apply Finset.sum_congr rfl
            intro i hi
            exact (hinner i).symm
