import AFTD.Prelude

/-!
# balanced_chain_previous_grid

Topic: combinatorics   Node: d8630ebdb6b6

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, on the size question in Section 7 of arXiv:2612.39219.

For a nonzero residue j below p, every rank i has a preceding rank z at distance at most 2p that is zero or even with z/2 congruent to j modulo p. The rank z may be i.
-/

open Finset in
theorem balanced_chain_previous_grid {p j : ℕ} (hp : 0 < j) (jp : j < p)
    (n : ℕ) (i : Fin (n+1)) :
    ∃ z : Fin (n+1), z ≤ i ∧ i.val ≤ z.val + 2*p ∧
      (z.val = 0 ∨ (z.val % 2 = 0 ∧ z.val / 2 % p = j)) := by
  by_cases early : i.val / 2 < j
  · refine ⟨⟨0, by omega⟩, ?_, ?_, Or.inl rfl⟩
    · exact Nat.zero_le i.val
    · change i.val ≤ 0 + 2*p
      omega
  let q := j + p*((i.val / 2 - j)/p)
  have decomp := Nat.mod_add_div (i.val / 2 - j) p
  have rem := Nat.mod_lt (i.val / 2 - j) (show 0 < p by omega)
  have lo : 2*q ≤ i.val := by unfold q; omega
  have hi : i.val ≤ 2*q + 2*p := by unfold q; omega
  refine ⟨⟨2*q, lt_of_le_of_lt lo i.isLt⟩, lo, hi, Or.inr ⟨?_, ?_⟩⟩
  · change 2*q % 2 = 0
    omega
  · change (2*q / 2) % p = j
    rw [show 2*q / 2 = q by omega]
    unfold q
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt jp]
