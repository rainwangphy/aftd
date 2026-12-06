import AFTD.Prelude
import AFTD.Kb.Tcs.AreCompatiblePermutations
import AFTD.Kb.Tcs.PathNeighbors
import AFTD.Kb.Tcs.PathAdjMatrix

/-!
# compatible_perm_distinct_neighbors_pair

Topic: combinatorics   Node: 09eafe8c760f

Provenance: formalization of a published result. Source: arXiv:2611.40762 Lemma 5.4

For every odd integer n ≥ 5, distinct vertices a and b in Fin n, and compatible permutations π and σ of Fin n satisfying are_compatible_permutations π σ, the ordered pairs of neighbor sets at a and b are distinct: (path_neighbors π a, path_neighbors π b) ≠ (path_neighbors σ a, path_neighbors σ b).
-/

/-- Distinct compatible permutations in odd dimension n >= 5 cannot have the same neighbor sets at two distinct vertices. -/
theorem compatible_perm_distinct_neighbors_pair (n : ℕ) (hn_odd : Odd n) (hn : 5 ≤ n)
    (a b : Fin n) (hab : a ≠ b) {π σ : Equiv.Perm (Fin n)}
    (h_compat : are_compatible_permutations π σ) :
    (path_neighbors π a, path_neighbors π b) ≠ (path_neighbors σ a, path_neighbors σ b) := by
  intro h_eq
  have h_not_even : ¬ Even n := by
    intro ⟨k, hk⟩
    obtain ⟨m, hm⟩ := hn_odd
    omega
  have h_rank : (path_adj_matrix π + path_adj_matrix σ).rank = n - 1 := by
    have h_c := h_compat
    dsimp [are_compatible_permutations] at h_c
    rwa [if_neg h_not_even] at h_c
  have h_eq_a : path_neighbors π a = path_neighbors σ a := (Prod.mk.injEq ..).mp h_eq |>.1
  have h_eq_b : path_neighbors π b = path_neighbors σ b := (Prod.mk.injEq ..).mp h_eq |>.2
  let A := path_adj_matrix π + path_adj_matrix σ
  have h_col_a : A.col a = 0 := by
    ext x
    change (path_adj_matrix π + path_adj_matrix σ) x a = 0
    rw [Matrix.add_apply]
    have hπ : path_adj_matrix π x a = if x ∈ path_neighbors π a then (1 : ZMod 2) else 0 := by
      dsimp [path_adj_matrix, path_neighbors]
      congr 1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hσ : path_adj_matrix σ x a = if x ∈ path_neighbors σ a then (1 : ZMod 2) else 0 := by
      dsimp [path_adj_matrix, path_neighbors]
      congr 1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hπ, hσ, h_eq_a, CharTwo.add_self_eq_zero]
  have h_col_b : A.col b = 0 := by
    ext x
    change (path_adj_matrix π + path_adj_matrix σ) x b = 0
    rw [Matrix.add_apply]
    have hπ : path_adj_matrix π x b = if x ∈ path_neighbors π b then (1 : ZMod 2) else 0 := by
      dsimp [path_adj_matrix, path_neighbors]
      congr 1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hσ : path_adj_matrix σ x b = if x ∈ path_neighbors σ b then (1 : ZMod 2) else 0 := by
      dsimp [path_adj_matrix, path_neighbors]
      congr 1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hπ, hσ, h_eq_b, CharTwo.add_self_eq_zero]
  have h_span_le : Submodule.span (ZMod 2) (Set.range A.col) ≤
      Submodule.span (ZMod 2) (A.col '' (Finset.univ \ {a, b} : Finset (Fin n))) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hia : i = a
    · rw [hia, h_col_a]
      exact Submodule.zero_mem _
    · by_cases hib : i = b
      · rw [hib, h_col_b]
        exact Submodule.zero_mem _
      · apply Submodule.subset_span
        refine ⟨i, ?_, rfl⟩
        simp [hia, hib]
  have h_finrank_le_card :
      Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) (A.col '' (Finset.univ \ {a, b} : Finset (Fin n)))) ≤
        (Finset.univ \ {a, b} : Finset (Fin n)).card := by
    classical
    let s : Finset (Fin n → ZMod 2) := (Finset.univ \ {a, b}).image A.col
    have h := finrank_span_finset_le_card (R := ZMod 2) s
    have hs : (s : Set (Fin n → ZMod 2)) = A.col '' (Finset.univ \ {a, b} : Finset (Fin n)) := by
      simp [s]
    change Set.finrank (ZMod 2) (A.col '' (Finset.univ \ {a, b} : Finset (Fin n))) ≤ _
    rw [← hs]
    exact h.trans Finset.card_image_le
  have h_card : (Finset.univ \ {a, b} : Finset (Fin n)).card = n - 2 := by
    rw [Finset.card_sdiff]
    have h2 : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab
    have hsub : ({a, b} : Finset (Fin n)) ∩ Finset.univ = {a, b} := Finset.inter_univ _
    rw [Finset.card_fin, hsub, h2]
  have h_rank_le : A.rank ≤ n - 2 := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact (Submodule.finrank_mono h_span_le).trans (h_finrank_le_card.trans_eq h_card)
  have : A.rank = n - 1 := h_rank
  omega
