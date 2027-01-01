import AFTD.Prelude
import AFTD.Kb.Tcs.TournamentSkewMatrix
import AFTD.Kb.Tcs.SahooTournamentMatrix

/-!
# tournament_hermitian_matrix_eq_all_ones_sub_one_add_i_smul_skew

Topic: graphs   Node: 0f4c2b1761bb

Provenance: helper lemma. arXiv:2612.48747, Section 1 (Hermitian Spectra and Determinants of Tournaments)

For any natural number n and any directed graph T of type Digraph (Fin n), sahoo_tournament_matrix T = (Matrix.of (fun _ _ => (1 : ℂ)) - 1) + Complex.I • tournament_skew_matrix T.
-/

open scoped Classical Matrix in
/-- The Hermitian tournament matrix decomposes as (J - I) + i * S. -/
theorem tournament_hermitian_matrix_eq_all_ones_sub_one_add_i_smul_skew {n : ℕ} (T : Digraph (Fin n)) :
    sahoo_tournament_matrix T =
      (Matrix.of (fun _ _ => (1 : ℂ)) - 1) + Complex.I • tournament_skew_matrix T := by
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
             Matrix.of_apply, sahoo_tournament_matrix, tournament_skew_matrix]
  split_ifs <;> ring
