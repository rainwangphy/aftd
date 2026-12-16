import AFTD.Prelude

/-!
# q_ed_ou_a

Topic: combinatorics   Node: db139a833088

Provenance: formalization of a published result. Source: arXiv:2611.38934, Section 1 and Section 10

The number of non-unitary partitions of n (all parts at least 2) with unrestricted odd parts lying above distinct even parts, in Convention (A) where pure odd partitions are excluded.
-/

/-- Number of non-unitary partitions of n with unrestricted odd parts lying above distinct even parts, in Convention (A). -/
def q_ed_ou_a (n : ℕ) : ℕ := Fintype.card { p : Nat.Partition n //
    (∀ x ∈ p.parts, 2 ≤ x) ∧
    (p.parts.filter Even).Nodup ∧
    (∀ e ∈ p.parts, Even e → ∀ o ∈ p.parts, Odd o → e < o) ∧
    ¬ ∀ x ∈ p.parts, Odd x }
