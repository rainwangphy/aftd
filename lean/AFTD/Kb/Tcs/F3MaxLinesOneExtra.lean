import AFTD.Prelude
import AFTD.Kb.Tcs.F3LineCount
import AFTD.Kb.Tcs.F3MaxLines
import AFTD.Kb.Tcs.F3LineCountOneExtra
import AFTD.Kb.Tcs.F3RigidityOneExtra

/-!
# f3_max_lines_one_extra

Topic: combinatorics   Node: 0507faa455b1

Provenance: original. Related work: arXiv:2612.49715, Conjecture 1.1. Theorem 1.2 and Corollary 1.3 treat sizes through 27. Section 6 describes the remaining dimension question for sizes 28 through 81.

For all natural numbers n and d with 3 ≤ d < n, six times f3_max_lines n (3^d+1) equals 3^d times (3^d−1).
-/

theorem f3_max_lines_one_extra {n d : ℕ} (hd : 3 ≤ d) (hn : d < n) :
    6 * f3_max_lines n (3^d+1) = 3^d * (3^d-1) := by
  let C := (Finset.univ : Finset (Fin n → ZMod 3)).powersetCard (3^d+1)
  obtain ⟨S,hS,hl⟩ := f3_line_count_one_extra hn
  have hmem : S ∈ C := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hS⟩
  obtain ⟨T,hT,ht⟩ := Finset.exists_mem_eq_sup C ⟨S,hmem⟩ f3_line_count
  have hcomp : f3_line_count S ≤ C.sup f3_line_count := Finset.le_sup hmem
  rw [ht] at hcomp
  change 6 * C.sup f3_line_count = _
  rw [ht]
  exact (f3_rigidity_one_extra T hd (Finset.mem_powersetCard.mp hT).2
    (hl.trans (Nat.mul_le_mul_left 6 hcomp))).1
