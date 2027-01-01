import AFTD.Prelude
import AFTD.Kb.Tcs.F3LineCount
import AFTD.Kb.Tcs.F3LineCountMono
import AFTD.Kb.Tcs.F3LineCountSubspace

/-!
# f3_line_count_one_extra

Topic: combinatorics   Node: c87e9b3691d8

Provenance: helper lemma. Counting step for OP-4857, arXiv:2612.49715, Conjecture 1.1.

For n > d there is a set of 3^d+1 points of ternary n-space containing at least 3^d(3^d−1)/6 lines.
-/

theorem f3_line_count_one_extra {n d : ℕ} (hd : d < n) :
    ∃ S : Finset (Fin n → ZMod 3), S.card = 3^d + 1 ∧
      3^d * (3^d - 1) ≤ 6 * f3_line_count S := by
  obtain ⟨A,hA,hl⟩ := f3_line_count_subspace hd.le
  have hcap : 3^d + 1 ≤ (Finset.univ : Finset (Fin n → ZMod 3)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact Nat.pow_lt_pow_right (by decide : 1 < 3) hd
  obtain ⟨S,hs,_,hc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ A)
    (by rw [hA]; exact Nat.le_succ _) hcap
  exact ⟨S,hc,hl.symm.le.trans (Nat.mul_le_mul_left 6 (f3_line_count_mono hs))⟩
