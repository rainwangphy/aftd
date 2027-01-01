import AFTD.Prelude
import AFTD.Kb.Tcs.F3MaxLines
import AFTD.Kb.Tcs.F3LineCountCompress
import AFTD.Kb.Tcs.F3LineCount

/-!
# f3_line_dimension_conjecture

Topic: combinatorics   Node: 72960d63641a

Provenance: original. Related work: arXiv:2612.49715, Conjecture 1.1. Theorem 1.2 and Corollary 1.3 treat sizes through 27. Section 6 describes the remaining dimension question for sizes 28 through 81.

For all natural numbers m and n such that m ≥ 1 and Nat.clog 3 m ≤ n, f3_max_lines n m equals f3_max_lines (Nat.clog 3 m) m. Here Nat.clog 3 m is the ceiling of the base-three logarithm of m.
-/

theorem f3_line_dimension_conjecture (m n : ℕ) (hm : 1 ≤ m) (hn : Nat.clog 3 m ≤ n) :
    f3_max_lines n m = f3_max_lines (Nat.clog 3 m) m := by
  have le (k d : ℕ) (h : m ≤ 3^d) : f3_max_lines k m ≤ f3_max_lines d m := by
    unfold f3_max_lines
    apply Finset.sup_le
    intro S hs
    have he := (Finset.mem_powersetCard.mp hs).2
    obtain ⟨R,hr,hw⟩ := f3_line_count_compress d S (he.trans_le h)
    exact hw.trans (Finset.le_sup (f := f3_line_count)
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ R,hr.trans he⟩))
  exact le_antisymm (le _ _ ((Nat.clog_le_iff_le_pow (by decide : 1 < 3)).mp le_rfl))
    (le _ _ ((Nat.clog_le_iff_le_pow (by decide : 1 < 3)).mp hn))
