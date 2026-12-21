import AFTD.Prelude

/-!
# op3880_bond_swap

Topic: combinatorics   Node: cb9c5751d3de

Provenance: helper lemma. step towards op3880_checkerboard_parallel_swap_optimal_all_depths

The adjacent transposition of the bond between positions i-1 and i of Fin n; the identity if i is not a valid bond index (1 ≤ i < n).
-/

/-- Adjacent bond swap on Fin n at bond index i, or the identity outside 1 ≤ i < n. -/
def op3880_bond_swap (n i : ℕ) : Equiv.Perm (Fin n) := if h : 1 ≤ i ∧ i < n then
    Equiv.swap ⟨i - 1, Nat.lt_of_le_of_lt (Nat.sub_le i 1) h.2⟩ ⟨i, h.2⟩
  else 1
