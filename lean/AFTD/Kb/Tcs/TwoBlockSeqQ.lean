import AFTD.Prelude

/-!
# two_block_seq_Q

Topic: combinatorics   Node: 503a9307665a

Provenance: formalization of a published result. Source: scout/2612-48612-exact-book-ramsey-numbers-from-two-block-constructions-and.md:229

Given an explicit natural number parameter m, a finite set B : Finset (ZMod m), and an element j : ZMod m, two_block_seq_Q m B j is the integer defined to be 1 if j ∈ B and -1 if j ∉ B.
-/

/-- The sequence Q on ZMod m taking value 1 on B and -1 outside B. -/
def two_block_seq_Q (m : ℕ) (B : Finset (ZMod m)) (j : ZMod m) : ℤ := if j ∈ B then 1 else -1
