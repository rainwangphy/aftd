import AFTD.Prelude

/-!
# bw_od_eu_pred

Topic: combinatorics   Node: 5af129f5cb93

Provenance: helper lemma. step towards parity_bias_non_unitary_bw_odd

Predicate on a partition of n: all parts at least 2, the odd parts are distinct, and every odd part is smaller than every even part (the class counted by q_od_eu_bw).
-/

/-- The BW class of partitions with distinct odd parts all lying below the even parts. -/
def bw_od_eu_pred (n : ℕ) (p : Nat.Partition n) : Prop := (∀ x ∈ p.parts, 2 ≤ x) ∧ (p.parts.filter Odd).Nodup ∧
    (∀ o ∈ p.parts, Odd o → ∀ e ∈ p.parts, Even e → o < e)
