import AFTD.Prelude
import AFTD.Kb.Tcs.TrioHardPattern
import AFTD.Kb.Tcs.TrioLeftPeakedCore

/-!
# trio_left_peaked_min_length

Topic: combinatorics   Node: 08fbadd5016a

Provenance: helper lemma. arXiv:2612.25518, Definition 2.1 and Section 4.3. Lower bound on the length for the left-oriented case of Open Problem 6.2.

Every hard pattern s with a peaked stripped left core has at least eleven entries, that is N ≥ 10.
-/

theorem trio_left_peaked_min_length (s : List ℕ) (hs : trio_hard_pattern s)
    (hc : trio_left_peaked_core s) : 11 ≤ s.length := by
  dsimp [trio_hard_pattern] at hs
  dsimp [trio_left_peaked_core] at hc
  rcases hs with ⟨hN4, hNeven, -, -, -, hN1_two, -, h_no_adj, k, hk1, hkN1, hkeven, hk2⟩
  rcases hc with ⟨i, j, hi1, hij, hjN1, hieven, -, hjodd, hj2, hmin⟩
  have hjk : (j : ℕ) < k := hmin k hk1 hkN1 hkeven hk2
  have h_k_ne_j1 : (k : ℕ) ≠ j + 1 := by
    intro h
    have hj_lt_N : (j : ℕ) + 1 < s.length - 1 := by omega
    have hj_ge_1 : 1 ≤ (j : ℕ) := by omega
    have := h_no_adj j hj_ge_1 hj_lt_N hj2
    rw [← h] at this
    exact this hk2
  have hk_ge_6 : 6 ≤ (k : ℕ) := by omega
  have h_k_ne_N2 : (k : ℕ) ≠ s.length - 1 - 2 := by
    intro h
    have hk_lt_N : (k : ℕ) + 1 < s.length - 1 := by omega
    have hk_ge_1 : 1 ≤ (k : ℕ) := by omega
    have := h_no_adj k hk_ge_1 hk_lt_N hk2
    have h_eq : (k : ℕ) + 1 = s.length - 1 - 1 := by omega
    rw [h_eq] at this
    exact this hN1_two
  omega
