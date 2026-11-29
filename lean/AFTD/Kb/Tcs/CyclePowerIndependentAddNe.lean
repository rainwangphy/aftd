import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphCyclePower

/-!
# cycle_power_independent_add_ne

Topic: combinatorics   Node: ae8dd3b17d11

Provenance: helper lemma. arXiv:2611.34620 Lemma 3.2

Let $r \ge 1$ and $n \ge 2r+1$. In the cycle power graph $C_n^r$ on $\mathbb{Z}_n$, if $I \subseteq \mathbb{Z}_n$ is an independent set, then for all $x, y \in I$, $y \ne x + r$.
-/

/-- In an independent set of C_n^r with n ≥ 2r+1 and r ≥ 1, no two vertices differ by exactly r around the cycle. -/
theorem cycle_power_independent_add_ne
    (n r : ℕ) (hr : 1 ≤ r) (hn : 2 * r + 1 ≤ n)
    (I : Finset (ZMod n))
    (hI_indep : (simple_graph_cycle_power n r).IsIndepSet (I : Set (ZMod n)))
    {x y : ZMod n} (hx : x ∈ I) (hy : y ∈ I) :
    y ≠ x + (r : ZMod n) := by
  intro hxy
  have hr_lt_n : r < n := by omega
  have hne : x ≠ y := by
    intro h
    have h0 : (r : ZMod n) = 0 := by
      have h1 : x + (r : ZMod n) = x + (0 : ZMod n) := by
        rw [add_zero]
        exact (h.trans hxy).symm
      exact add_left_cancel h1
    have hv : (r : ZMod n).val = 0 := by rw [h0]; exact ZMod.val_zero
    rw [ZMod.val_cast_of_lt hr_lt_n] at hv
    omega
  have hmin : min (x - y).val (y - x).val ≤ r := by
    have hdiff : y - x = (r : ZMod n) := by
      rw [hxy]; ring
    have hv : (y - x).val = r := by rw [hdiff, ZMod.val_cast_of_lt hr_lt_n]
    calc min (x - y).val (y - x).val ≤ (y - x).val := min_le_right _ _
      _ = r := hv
  have hadj : (simple_graph_cycle_power n r).Adj x y := ⟨hne, hmin⟩
  exact hI_indep (by exact hx) (by exact hy) hne hadj
