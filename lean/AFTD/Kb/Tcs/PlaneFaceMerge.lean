import AFTD.Prelude

/-!
# plane_face_merge

Topic: graphs   Node: 959a9e47bd06

Provenance: formalization of a published result. Source: arXiv:2612.48978 §6.1, covering relation on degree statistics. Each copy of c represents a face of degree 2c.

For multisets d,e of natural numbers, plane_face_merge d e holds if and only if there exist a multiset l of natural numbers with every entry positive and natural numbers a,b,c all at least two such that a + b = c + 1, d = a ::ₘ b ::ₘ l and e = c ::ₘ l. The two removed occurrences may have the same value.
-/

noncomputable def plane_face_merge (d e : Multiset ℕ) : Prop :=
  ∃ (l : Multiset ℕ) (a b c : ℕ), (∀ i ∈ l, 0 < i) ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
    a + b = c + 1 ∧ d = a ::ₘ b ::ₘ l ∧ e = c ::ₘ l
