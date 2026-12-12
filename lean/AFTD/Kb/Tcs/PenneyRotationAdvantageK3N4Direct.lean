import AFTD.Prelude

/-!
# penney_rotation_advantage_k3_n4_direct

Topic: combinatorics   Node: 4d8e34166745

Provenance: formalization of a published result. Source: arXiv:2611.28063 Section 7, Question 7.1 & Appendix A Table 5

For k = 3 and n = 4, for every permutation A in S_3, the number of permutations in S_4 whose first consecutive occurrence from {A, R(A)} is at the final window and matches R(A) is strictly greater than the number whose first occurrence is at the final window and matches A.
-/

/-- The k = 3, n = 4 base case of OP-2230: b_4 > a_4 for all permutations A in S_3. -/
theorem penney_rotation_advantage_k3_n4_direct :
    ∀ A : Equiv.Perm (Fin 3),
      let B := (Equiv.subRight (1 : Fin 3)).trans A
      let matches_pat := fun (σ : Equiv.Perm (Fin 4)) (i : ℕ) (hik : i + 3 ≤ 4) (π : Equiv.Perm (Fin 3)) =>
        ∀ x y : Fin 3, σ ⟨i + x.val, by omega⟩ < σ ⟨i + y.val, by omega⟩ ↔ π x < π y
      haveI : ∀ (σ : Equiv.Perm (Fin 4)) (i : ℕ) (hik : i + 3 ≤ 4) (π : Equiv.Perm (Fin 3)),
          Decidable (matches_pat σ i hik π) := fun σ i hik π => by
        dsimp [matches_pat]; infer_instance
      (Finset.univ.filter (fun (σ : Equiv.Perm (Fin 4)) =>
        (∀ (i : ℕ) (hi : i < 4 - 3),
          ¬ matches_pat σ i (by omega) A ∧ ¬ matches_pat σ i (by omega) B) ∧
        matches_pat σ (4 - 3) (by omega) B)).card >
      (Finset.univ.filter (fun (σ : Equiv.Perm (Fin 4)) =>
        (∀ (i : ℕ) (hi : i < 4 - 3),
          ¬ matches_pat σ i (by omega) A ∧ ¬ matches_pat σ i (by omega) B) ∧
        matches_pat σ (4 - 3) (by omega) A)).card := by
  decide
