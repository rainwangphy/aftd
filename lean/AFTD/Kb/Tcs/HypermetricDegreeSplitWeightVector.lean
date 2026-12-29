import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricDegree
import AFTD.Kb.Tcs.SplitWeightVector

/-!
# hypermetric_degree_split_weight_vector

Topic: combinatorics   Node: 6d23d8321386

Provenance: formalization of a published result. Source: arXiv:2612.38194 Proposition 4.1

Let h be a vector of nonzero integers summing to 1 whose last entry is α + β with α * β > 0, and let g be obtained by splitting the last entry into α and β. Then d(g) = d(h) - α * β and d(g) > 0.
-/

/-- Degree change and positivity under same-sign weight splitting. -/
lemma hypermetric_degree_split_weight_vector (m : ℕ) (h : Fin (m + 1) → ℤ) (α β : ℤ)
    (h_nonzero : ∀ i, h i ≠ 0) (h_α : α ≠ 0) (h_β : β ≠ 0)
    (h_sign : 0 < α * β)
    (h_split : h (Fin.last m) = α + β)
    (h_sum : ∑ i : Fin (m + 1), h i = 1) :
    let g := split_weight_vector m h α β
    hypermetric_degree g = hypermetric_degree h - α * β ∧
    0 < hypermetric_degree g := by
  set g : Fin (m + 2) → ℤ := split_weight_vector m h α β
  have hsum_g : (∑ i : Fin (m + 2), (g i : ℝ)^2)
      = (∑ i : Fin m, (h i.castSucc : ℝ)^2) + (α : ℝ)^2 + (β : ℝ)^2 := by
    have hgcast : ∀ i : Fin (m + 1), (g i.castSucc : ℤ) =
        (Fin.snoc (fun j : Fin m => h j.castSucc) α : Fin (m + 1) → ℤ) i := by
      intro i
      simp [g, split_weight_vector, Fin.snoc_castSucc]
    rw [Fin.sum_univ_castSucc (fun i : Fin (m + 2) => (g i : ℝ)^2)]
    simp only [hgcast]
    rw [Fin.sum_univ_castSucc (fun i : Fin (m + 1) =>
      (((Fin.snoc (fun j : Fin m => h j.castSucc) α : Fin (m + 1) → ℤ) i : ℝ)^2))]
    simp [Fin.snoc_castSucc, Fin.snoc_last, g, split_weight_vector]
  have hsum_h : (∑ i : Fin (m + 1), (h i : ℝ)^2)
      = (∑ i : Fin m, (h i.castSucc : ℝ)^2) + ((α + β : ℤ) : ℝ)^2 := by
    rw [Fin.sum_univ_castSucc (fun i : Fin (m + 1) => (h i : ℝ)^2)]
    rw [h_split]
  have hdegree : hypermetric_degree g = hypermetric_degree h - (α : ℝ) * (β : ℝ) := by
    rw [hypermetric_degree, hypermetric_degree, hsum_g, hsum_h]
    push_cast
    ring
  have hg_nonzero : ∀ i : Fin (m + 2), g i ≠ 0 := by
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
      · simp [g, split_weight_vector, Fin.snoc_castSucc]
        exact h_nonzero k.castSucc
      · simp [g, split_weight_vector, Fin.snoc_castSucc, Fin.snoc_last]
        exact h_α
    · simp [g, split_weight_vector, Fin.snoc_last]
      exact h_β
  have hterm : ∀ i : Fin (m + 2), (1 : ℝ) ≤ (g i : ℝ)^2 := by
    intro i
    have hInt : (1 : ℤ) ≤ |g i| := Int.one_le_abs (hg_nonzero i)
    have habs : (1 : ℝ) ≤ |(g i : ℝ)| := by
      have hcast : ((1 : ℤ) : ℝ) ≤ ((|g i| : ℤ) : ℝ) := by exact_mod_cast hInt
      simpa using hcast
    have hsq := (sq_le_sq (a := (1 : ℝ)) (b := (g i : ℝ))).2 (by simpa using habs)
    simpa using hsq
  have hsum_ge : (∑ i : Fin (m + 2), (1 : ℝ)) ≤ (∑ i : Fin (m + 2), (g i : ℝ)^2) :=
    Finset.sum_le_sum (fun i _ => hterm i)
  have hsum_one : (∑ i : Fin (m + 2), (1 : ℝ)) = (m + 2 : ℝ) := by simp
  have hgt1 : (1 : ℝ) < (∑ i : Fin (m + 2), (g i : ℝ)^2) := by
    have h2 : (2 : ℝ) ≤ (∑ i : Fin (m + 2), (1 : ℝ)) := by
      rw [hsum_one]
      have : (0 : ℝ) ≤ m := by positivity
      linarith
    linarith
  have hpos : 0 < hypermetric_degree g := by
    rw [hypermetric_degree]
    linarith
  exact ⟨hdegree, hpos⟩
