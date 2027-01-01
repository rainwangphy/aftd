import AFTD.Prelude

/-!
# voronoi_line_unchanged_ranks

Topic: combinatorics   Node: 9fcffc03907d

Provenance: helper lemma. Exact worst-case scores in the one-round discrete Voronoi game on a line, v1.0 (https://joshuawicoff.com/voronoi-game-line/Voronoi-Line-v1.0.pdf), submitted by @jowicoff in rainwangphy/aftd-platform issue #9, Sections 1–2. Counting step for the matching response.

For a monotone natural sequence r, among the first n steps at most r n change the value.
-/

theorem voronoi_line_unchanged_ranks (r : ℕ → ℕ) (hr : Monotone r) (n : ℕ) :
    n ≤ ((Finset.range n).filter (fun i => r i = r (i+1))).card + r n := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range n)
    (fun i => r i = r (i+1))
  rw [Finset.card_range] at h
  have b : ((Finset.range n).filter (fun i => ¬r i = r (i+1))).card ≤ r n - r 0 := by
    rw [← Finset.sum_range_tsub hr, Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i _
    have : r i ≤ r (i+1) := hr (Nat.le_succ i)
    split <;> omega
  omega
