import AFTD.Prelude

/-!
# q3_hash_code_max_size

Topic: combinatorics   Node: 7625d5a749d9

Provenance: formalization of a published result. Source: arXiv:2612.20852, Section 1.1

For integers q and m, the maximum size M_q(m) of a (q, 3)-hash code of length m over Fin q is the supremum of the cardinalities of all finite sets C of words of length m over Fin q in which every three distinct codewords are separated in at least one coordinate.
-/

/-- The maximum size M_q(m) of a (q,3)-hash code of length m over an alphabet of size q. -/
noncomputable def q3_hash_code_max_size (q m : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ C : Finset (Fin m → Fin q),
    (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → y ≠ z → x ≠ z →
      ∃ i : Fin m, x i ≠ y i ∧ y i ≠ z i ∧ x i ≠ z i) ∧ C.card = k}
