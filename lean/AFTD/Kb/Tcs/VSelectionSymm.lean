import AFTD.Prelude
import AFTD.Kb.Tcs.VSelection
import AFTD.Kb.Tcs.ComparisonTree
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.VSelectionLeIff
import AFTD.Kb.Tcs.ComparisonTreeEval
import AFTD.Kb.Tcs.ComparisonTreeDepth
import AFTD.Kb.Tcs.ComparisonTreeSelectsRank
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# v_selection_symm

Topic: algorithms   Node: 74e05ed00ce1

Provenance: formalization of a published result. Source: folklore

For any natural numbers $n$ and $i$ with $1 \le i \le n$, the worst-case comparison complexity of selecting the $i$-th element among $n$ keys equals that of selecting the $(n - i + 1)$-th element, that is, $V_i(n) = V_{n - i + 1}(n)$.
-/

def v_selection_symm_tree_rev {n : ℕ} : ComparisonTree n → ComparisonTree n
  | .leaf ans => .leaf ans
  | .branch i j l r => .branch j i (v_selection_symm_tree_rev l) (v_selection_symm_tree_rev r)

lemma v_selection_symm_tree_rev_depth {n : ℕ} (T : ComparisonTree n) :
    comparison_tree_depth (v_selection_symm_tree_rev T) = comparison_tree_depth T := by
  induction T with
  | leaf ans => rfl
  | branch i j l r ihl ihr =>
    simp only [v_selection_symm_tree_rev, comparison_tree_depth, ihl, ihr]

lemma v_selection_symm_tree_rev_eval {n : ℕ} (T : ComparisonTree n) (σ : Equiv.Perm (Fin n)) :
    comparison_tree_eval σ (v_selection_symm_tree_rev T) =
      comparison_tree_eval (σ.trans Fin.revPerm) T := by
  induction T with
  | leaf ans => rfl
  | branch i j l r ihl ihr =>
    simp only [v_selection_symm_tree_rev, comparison_tree_eval]
    have h_lt : ((σ.trans Fin.revPerm) i < (σ.trans Fin.revPerm) j) ↔ σ j < σ i := by
      change (σ i).rev < (σ j).rev ↔ σ j < σ i
      exact Fin.rev_lt_rev
    rw [ihl, ihr]
    by_cases h : σ j < σ i
    · rw [if_pos h, if_pos (h_lt.mpr h)]
    · rw [if_neg h, if_neg (mt h_lt.mp h)]

lemma v_selection_symm_tree_rev_selects {n : ℕ} (T : ComparisonTree n) (r : Fin n)
    (hT : comparison_tree_selects_rank T r) :
    comparison_tree_selects_rank (v_selection_symm_tree_rev T) r.rev := by
  intro σ
  have h_eval := v_selection_symm_tree_rev_eval T σ
  rw [h_eval]
  have h_sel := hT (σ.trans Fin.revPerm)
  change (σ (comparison_tree_eval (σ.trans Fin.revPerm) T)).rev = r at h_sel
  rw [← Fin.rev_inj, Fin.rev_rev]
  exact h_sel

/-- Symmetry of comparison selection complexity: selecting rank i has the same complexity as selecting rank n - i + 1. -/
theorem v_selection_symm (n i : ℕ) (h1 : 0 < i) (h2 : i ≤ n) :
    v_selection n i = v_selection n (n - i + 1) := by
  have hj1 : 0 < n - i + 1 := by omega
  have hj2 : n - i + 1 ≤ n := by omega
  have h_le : ∀ a b : ℕ, 0 < a → a ≤ n → b = n - a + 1 → v_selection n a ≤ v_selection n b := by
    intro a b ha1 ha2 hb
    have hb1 : 0 < b := by omega
    have hb2 : b ≤ n := by omega
    rw [v_selection_le_iff n a (v_selection n b) ha1 ha2]
    obtain ⟨T, hT_sel, hT_depth⟩ := (v_selection_le_iff n b (v_selection n b) hb1 hb2).mp (le_refl _)
    refine ⟨v_selection_symm_tree_rev T, ?_, ?_⟩
    · have h_rev_sel := v_selection_symm_tree_rev_selects T ⟨b - 1, by omega⟩ hT_sel
      have h_rank : (Fin.rev (⟨b - 1, by omega⟩ : Fin n)) = ⟨a - 1, by omega⟩ := by
        ext
        simp only [Fin.rev]
        omega
      rwa [h_rank] at h_rev_sel
    · rwa [v_selection_symm_tree_rev_depth]
  apply le_antisymm
  · exact h_le i (n - i + 1) h1 h2 rfl
  · have h_symm : i = n - (n - i + 1) + 1 := by omega
    exact h_le (n - i + 1) i hj1 hj2 h_symm
