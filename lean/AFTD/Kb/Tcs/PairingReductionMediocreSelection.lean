import AFTD.Prelude
import AFTD.Kb.Tcs.MSelection
import AFTD.Kb.Tcs.VSelection
import AFTD.Kb.Tcs.PairingTreeExists
import AFTD.Kb.Tcs.VSelectionSymm
import AFTD.Kb.Tcs.ComparisonTreeSelectsRank
import AFTD.Kb.Tcs.ComparisonSelectionComplexity
import AFTD.Kb.Tcs.ComparisonTree
import AFTD.Kb.Tcs.ComparisonTreeDepth
import AFTD.Kb.Tcs.ComparisonTreeSelectsMediocre
import AFTD.Kb.Tcs.ComparisonTreeSelectsRankExists

/-!
# pairing_reduction_mediocre_selection

Topic: algorithms   Node: ec798bec5e4b

Provenance: formalization of a published result. Source: arXiv:2612.27009 Lemma 5

Let $k$ and $j$ be nonnegative integers and let $N = k + j + 1$. The minimum worst-case comparison complexity $M_{k, 2j+1}(2N)$ of finding a key with at least $k$ larger keys and at least $2j+1$ smaller keys among $2N$ keys satisfies $M_{k, 2j+1}(2N) \le N + V_{k+1}(N)$, where $V_{k+1}(N)$ is the minimum worst-case comparison complexity of selecting the $(k+1)$-th largest key among $N$ keys.
-/

/-- Pairing reduction: the worst-case comparison complexity M_{k, 2j+1}(2N) is at most N + V_{k+1}(N). -/
theorem pairing_reduction_mediocre_selection (k j : ℕ) :
    let N := k + j + 1
    m_selection k (2 * j + 1) (2 * N) ≤ N + v_selection N (k + 1) := by
  dsimp only
  have hsym : v_selection (k + j + 1) (k + 1) = v_selection (k + j + 1) (j + 1) := by
    rw [v_selection_symm (k + j + 1) (k + 1) (by omega) (by omega)]
    congr 1
    omega
  have hv : v_selection (k + j + 1) (j + 1)
      = comparison_selection_complexity (⟨j, by omega⟩ : Fin (k + j + 1)) := by
    rw [v_selection]
    rw [dif_pos (show 0 < j + 1 ∧ j + 1 ≤ k + j + 1 by omega)]
    congr 1
  rw [hsym]
  let S : Set ℕ := {d | ∃ T : ComparisonTree (k + j + 1),
    comparison_tree_selects_rank T (⟨j, by omega⟩ : Fin (k + j + 1)) ∧
      comparison_tree_depth T = d}
  have hS : S.Nonempty := by
    obtain ⟨T, hT⟩ := comparison_tree_selects_rank_exists (⟨j, by omega⟩ : Fin (k + j + 1))
    exact ⟨comparison_tree_depth T, T, hT, rfl⟩
  have hmem : sInf S ∈ S := Nat.sInf_mem hS
  obtain ⟨T, hTrank, hTdepth⟩ := hmem
  have hTdepth' : comparison_tree_depth T
      = comparison_selection_complexity (⟨j, by omega⟩ : Fin (k + j + 1)) := hTdepth
  obtain ⟨T', hmed, hdepth⟩ := pairing_tree_exists k j T hTrank
  have hmem' : comparison_tree_depth T' ∈
      {d | ∃ T' : ComparisonTree (2 * (k + j + 1)),
        comparison_tree_selects_mediocre T' k (2 * j + 1) ∧ comparison_tree_depth T' = d} :=
    ⟨T', hmed, rfl⟩
  calc
    m_selection k (2 * j + 1) (2 * (k + j + 1))
        = sInf {d | ∃ T' : ComparisonTree (2 * (k + j + 1)),
            comparison_tree_selects_mediocre T' k (2 * j + 1) ∧ comparison_tree_depth T' = d} := rfl
    _ ≤ comparison_tree_depth T' := Nat.sInf_le hmem'
    _ ≤ k + j + 1 + comparison_tree_depth T := hdepth
    _ = k + j + 1 + comparison_selection_complexity (⟨j, by omega⟩ : Fin (k + j + 1)) := by
        rw [hTdepth']
    _ = k + j + 1 + v_selection (k + j + 1) (j + 1) := by rw [hv]
