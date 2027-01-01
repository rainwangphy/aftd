import AFTD.Prelude
import AFTD.Kb.Tcs.TournamentSkewMatrix
import AFTD.Kb.Tcs.DigraphIsTournament

/-!
# tournament_skew_matrix_apply_swap

Topic: graphs   Node: a6108ab187b2

Provenance: helper lemma. arXiv:2612.48747, Section 1 (Hermitian Spectra and Determinants of Tournaments)

For any natural number n and any tournament T of type Digraph (Fin n) satisfying digraph_is_tournament T, the tournament skew matrix satisfies (tournament_skew_matrix T) j i = - (tournament_skew_matrix T) i j for all i, j : Fin n.
-/

open scoped Classical Matrix in
/-- The skew-symmetric adjacency matrix of a tournament satisfies S_ji = -S_ij. -/
theorem tournament_skew_matrix_apply_swap {n : ℕ} (T : Digraph (Fin n))
    (hT : digraph_is_tournament T) (i j : Fin n) :
    tournament_skew_matrix T j i = - tournament_skew_matrix T i j := by
  unfold tournament_skew_matrix
  simp only [Matrix.of_apply]
  by_cases h : i = j
  · subst h
    simp
  · have hne : j ≠ i := Ne.symm h
    obtain ⟨-, h_adj⟩ := hT
    have h_xor := h_adj i j h
    simp only [h, hne, if_false]
    by_cases hadj : T.Adj i j
    · have hnot : ¬ T.Adj j i := h_xor.mp hadj
      simp [hadj, hnot]
    · have hy : T.Adj j i := by
        by_contra hnj
        exact hadj (h_xor.mpr hnj)
      simp [hadj, hy]
