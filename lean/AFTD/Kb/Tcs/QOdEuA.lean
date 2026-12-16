import AFTD.Prelude

/-!
# q_od_eu_a

Topic: combinatorics   Node: 77ca32b531b3

Provenance: formalization of a published result. Source: arXiv:2611.38934, Section 1 and Section 10

The number of non-unitary partitions of n (all parts at least 2) with unrestricted even parts lying above distinct odd parts, in Convention (A) where pure even partitions are excluded.
-/

/-- Number of non-unitary partitions of n with unrestricted even parts lying above distinct odd parts, in Convention (A). -/
def q_od_eu_a (n : ℕ) : ℕ := Fintype.card { p : Nat.Partition n //
    (∀ x ∈ p.parts, 2 ≤ x) ∧
    (p.parts.filter Odd).Nodup ∧
    (∀ o ∈ p.parts, Odd o → ∀ e ∈ p.parts, Even e → o < e) ∧
    ¬ ∀ x ∈ p.parts, Even x }
