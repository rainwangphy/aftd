import AFTD.Prelude

/-!
# q_ed_ou_bw

Topic: combinatorics   Node: 0acb0b6e68a0

Provenance: formalization of a published result. Source: arXiv:2611.38934, Section 1

The number of non-unitary partitions of n (all parts at least 2) with unrestricted odd parts lying above distinct even parts, in Convention (BW) where pure partitions are included.
-/

/-- Number of non-unitary partitions of n with unrestricted odd parts lying above distinct even parts, in Convention (BW). -/
def q_ed_ou_bw (n : ℕ) : ℕ := Fintype.card { p : Nat.Partition n //
    (∀ x ∈ p.parts, 2 ≤ x) ∧
    (p.parts.filter Even).Nodup ∧
    (∀ e ∈ p.parts, Even e → ∀ o ∈ p.parts, Odd o → e < o) }
