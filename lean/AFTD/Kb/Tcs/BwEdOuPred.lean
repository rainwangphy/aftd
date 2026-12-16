import AFTD.Prelude

/-!
# bw_ed_ou_pred

Topic: combinatorics   Node: c50d65d4cfdd

Provenance: helper lemma. step towards parity_bias_non_unitary_bw_odd

Predicate on a partition of n: all parts at least 2, the even parts are distinct, and every even part is smaller than every odd part (the class counted by q_ed_ou_bw).
-/

/-- The BW class of partitions with distinct even parts all lying below the odd parts. -/
def bw_ed_ou_pred (n : ℕ) (p : Nat.Partition n) : Prop := (∀ x ∈ p.parts, 2 ≤ x) ∧ (p.parts.filter Even).Nodup ∧
    (∀ e ∈ p.parts, Even e → ∀ o ∈ p.parts, Odd o → e < o)
