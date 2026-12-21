import AFTD.Prelude

/-!
# hilton_milner_shell_bound

Topic: combinatorics   Node: 680a155bfcbe

Provenance: formalization of a published result. Source: arXiv:2612.29659, Section 1

The Hilton-Milner shell bound of index i for ambient dimension n, intersection threshold t, and multiplicity r is 2^(n - m_i) * ((∑ a ∈ Finset.range (i + 1), Nat.choose m_i a) + Nat.choose (m_i - 1) i - Nat.choose (m_i - i - 2) i + 1), where m_i = t + r * i + 1.
-/

/-- The cardinality bound of the i-th Hilton-Milner shell on m_i = t + r*i + 1 coordinates. -/
def hilton_milner_shell_bound (n t r i : ℕ) : ℕ := let m := t + r * i + 1
  2 ^ (n - m) * ((∑ a ∈ Finset.range (i + 1), Nat.choose m a) + Nat.choose (m - 1) i - Nat.choose (m - i - 2) i + 1)
