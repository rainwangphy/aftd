import AFTD.Prelude

/-!
# two_block_graph

Topic: combinatorics   Node: de685226016c

Provenance: formalization of a published result. Source: scout/2612-48612-exact-book-ramsey-numbers-from-two-block-constructions-and.md:214

Given an explicit natural number parameter m, finite sets A and B of type Finset (ZMod m), and an explicit hypothesis hA_symm that A is symmetric (∀ x : ZMod m, x ∈ A ↔ -x ∈ A), two_block_graph m A B hA_symm is the SimpleGraph on ZMod m ⊕ ZMod m whose adjacency relation is defined directly by cases: between Sum.inl i and Sum.inl k it is i ≠ k ∧ k - i ∈ A; between Sum.inr i and Sum.inr k it is i ≠ k ∧ k - i ∉ A; and between Sum.inl i and Sum.inr k (or Sum.inr k and Sum.inl i) it is k - i ∈ B.
-/

/-- The two-block graph on ZMod m ⊕ ZMod m with intra-block edges determined by A and cross-edges by B. -/
def two_block_graph (m : ℕ) (A B : Finset (ZMod m))
    (hA_symm : ∀ x, x ∈ A ↔ -x ∈ A) :
    SimpleGraph (ZMod m ⊕ ZMod m) where
  Adj
  | .inl i, .inl k => i ≠ k ∧ k - i ∈ A
  | .inr i, .inr k => i ≠ k ∧ k - i ∉ A
  | .inl i, .inr k => k - i ∈ B
  | .inr k, .inl i => k - i ∈ B
  symm := ⟨by
    rintro (i | i) (k | k) h
    · refine ⟨h.1.symm, ?_⟩
      rw [← neg_sub (k : ZMod m) i]
      exact (hA_symm _).mp h.2
    · exact h
    · exact h
    · refine ⟨h.1.symm, ?_⟩
      intro h_in
      apply h.2
      rw [← neg_sub (i : ZMod m) k]
      exact (hA_symm _).mp h_in⟩
  loopless := ⟨by
    rintro (i | i) h
    · exact h.1 rfl
    · exact h.1 rfl⟩
