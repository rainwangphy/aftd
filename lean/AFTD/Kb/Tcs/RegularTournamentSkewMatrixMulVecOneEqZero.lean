import AFTD.Prelude
import AFTD.Kb.Tcs.TournamentSkewMatrix
import AFTD.Kb.Tcs.DigraphIsTournament

/-!
# regular_tournament_skew_matrix_mul_vec_one_eq_zero

Topic: graphs   Node: 1342faeee7ca

Provenance: helper lemma. arXiv:2612.48747, Section 2 (Hermitian Spectra and Determinants of Tournaments)

For any natural number k, let T be a tournament of type Digraph (Fin (2 * k + 1)) satisfying digraph_is_tournament T such that every vertex has out-degree k (for all i, (Finset.univ.filter (fun j => T.Adj i j)).card = k). Then Matrix.mulVec (tournament_skew_matrix T) (fun _ => 1) = 0.
-/

open scoped Classical Matrix in
/-- For a regular tournament of odd order 2k + 1, S * 1 = 0. -/
theorem regular_tournament_skew_matrix_mul_vec_one_eq_zero {k : ℕ} (T : Digraph (Fin (2 * k + 1)))
    (hT : digraph_is_tournament T)
    (hreg : ∀ i : Fin (2 * k + 1), (Finset.univ.filter (fun j => T.Adj i j)).card = k) :
    Matrix.mulVec (tournament_skew_matrix T) (fun _ => 1) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
  have hcard_s : (Finset.univ.erase i).card = 2 * k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  have hfilter : (Finset.univ.erase i).filter (fun j => T.Adj i j) =
      Finset.univ.filter (fun j => T.Adj i j) := by
    ext j
    simp
    intro hj
    rintro rfl
    exact hT.1 j hj
  have hcard_adj : ((Finset.univ.erase i).filter (fun j => T.Adj i j)).card = k := by
    rw [hfilter, hreg i]
  have hcard_not : ((Finset.univ.erase i).filter (fun j => ¬ T.Adj i j)).card = k := by
    have hsplit := Finset.card_filter_add_card_filter_not (fun j => T.Adj i j) (s := Finset.univ.erase i)
    rw [hcard_adj, hcard_s] at hsplit
    omega
  have hdiag : tournament_skew_matrix T i i = 0 := by
    unfold tournament_skew_matrix
    simp
  have h_erase : ∑ j, tournament_skew_matrix T i j =
      tournament_skew_matrix T i i + ∑ j ∈ Finset.univ.erase i, tournament_skew_matrix T i j := by
    exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
  rw [h_erase, hdiag, zero_add]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun j => T.Adj i j)]
  have h1 : ∑ j ∈ (Finset.univ.erase i).filter (fun j => T.Adj i j), tournament_skew_matrix T i j = (k : ℂ) := by
    have : ∀ j ∈ (Finset.univ.erase i).filter (fun j => T.Adj i j), tournament_skew_matrix T i j = 1 := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_erase] at hj
      obtain ⟨⟨hjne, -⟩, hadj⟩ := hj
      unfold tournament_skew_matrix
      simp [Ne.symm hjne, hadj]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hcard_adj, nsmul_eq_mul, mul_one]
  have h2 : ∑ j ∈ (Finset.univ.erase i).filter (fun j => ¬ T.Adj i j), tournament_skew_matrix T i j = - (k : ℂ) := by
    have : ∀ j ∈ (Finset.univ.erase i).filter (fun j => ¬ T.Adj i j), tournament_skew_matrix T i j = -1 := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_erase] at hj
      obtain ⟨⟨hjne, -⟩, hnot⟩ := hj
      unfold tournament_skew_matrix
      simp [Ne.symm hjne, hnot]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hcard_not, nsmul_eq_mul, mul_neg_one]
  rw [h1, h2, add_neg_cancel]
