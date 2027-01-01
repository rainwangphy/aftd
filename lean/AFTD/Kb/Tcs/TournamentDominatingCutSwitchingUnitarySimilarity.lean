import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphIsTournament

/-!
# tournament_dominating_cut_switching_unitary_similarity

Topic: graphs   Node: 09601805385c

Provenance: formalization of a published result. Source: arXiv:2612.48747, Proposition 2.4

Let T be a tournament of type Digraph (Fin n) on vertices Fin n, and let X be a subset of vertices such that every vertex in X dominates every vertex not in X. Let A be the matrix with 0 on the diagonal, 1 + I for arcs u → v in T, and 1 - I for arcs v → u in T. Let T' be the matrix with 0 on the diagonal, 1 + I for forward arcs of the tournament obtained by reversing all arcs between X and its complement, and 1 - I for reverse arcs. Let D be the diagonal matrix with diagonal entry 1 for u ∈ X and I for u ∉ X. Then D * A * star D = T'.
-/

lemma tournament_dominating_cut_switching_unitary_similarity_neg_I_mul_one_add_I_mul_I :
    -(Complex.I * (1 + Complex.I) * Complex.I) = 1 + Complex.I := by
  calc -(Complex.I * (1 + Complex.I) * Complex.I)
    _ = -(Complex.I * Complex.I * (1 + Complex.I)) := by ring
    _ = -(-1 * (1 + Complex.I)) := by rw [Complex.I_mul_I]
    _ = 1 + Complex.I := by ring

lemma tournament_dominating_cut_switching_unitary_similarity_neg_I_mul_one_sub_I_mul_I :
    -(Complex.I * (1 - Complex.I) * Complex.I) = 1 - Complex.I := by
  calc -(Complex.I * (1 - Complex.I) * Complex.I)
    _ = -(Complex.I * Complex.I * (1 - Complex.I)) := by ring
    _ = -(-1 * (1 - Complex.I)) := by rw [Complex.I_mul_I]
    _ = 1 - Complex.I := by ring

open scoped Classical Matrix in
/-- Unitary similarity between tournament Hermitian matrices via dominating cut switching -/
theorem tournament_dominating_cut_switching_unitary_similarity
    {n : ℕ} (T : Digraph (Fin n)) (hT : digraph_is_tournament T)
    (X : Set (Fin n)) (hdom : ∀ u v, u ∈ X → v ∉ X → T.Adj u v)
    (A T' D : Matrix (Fin n) (Fin n) ℂ)
    (hA : A = Matrix.of fun u v => if u = v then 0 else if T.Adj u v then 1 + Complex.I else if T.Adj v u then 1 - Complex.I else 0)
    (hT' : T' = Matrix.of fun u v => if u = v then 0 else if (if (u ∈ X ∧ v ∉ X) ∨ (u ∉ X ∧ v ∈ X) then T.Adj v u else T.Adj u v) then 1 + Complex.I else if (if (v ∈ X ∧ u ∉ X) ∨ (v ∉ X ∧ u ∈ X) then T.Adj u v else T.Adj v u) then 1 - Complex.I else 0)
    (hD : D = Matrix.diagonal (fun u => if u ∈ X then 1 else Complex.I)) :
    D * A * star D = T' := by
  subst hA hT' hD
  ext u v
  have hstar : star (Matrix.diagonal (fun u => if u ∈ X then (1 : ℂ) else Complex.I)) =
    (Matrix.diagonal (fun u => if u ∈ X then (1 : ℂ) else Complex.I))ᴴ := rfl
  rw [hstar, Matrix.diagonal_conjTranspose]
  simp
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte]
    by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
    · simp [hu, hv]
    · have hadj : T.Adj u v := hdom u v hu hv
      have hnotadj : ¬ T.Adj v u := (hT.2 u v huv).mp hadj
      simp [hu, hv, hadj, hnotadj]
      ring_nf; rw [Complex.I_sq]; ring
    · have hadj : T.Adj v u := hdom v u hv hu
      have hnotadj : ¬ T.Adj u v := (hT.2 v u (Ne.symm huv)).mp hadj
      simp [hu, hv, hadj, hnotadj]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [hu, hv]
      rw [tournament_dominating_cut_switching_unitary_similarity_neg_I_mul_one_add_I_mul_I,
          tournament_dominating_cut_switching_unitary_similarity_neg_I_mul_one_sub_I_mul_I]
