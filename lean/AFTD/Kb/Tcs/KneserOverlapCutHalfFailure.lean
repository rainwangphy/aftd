import AFTD.Prelude

/-!
# kneser_overlap_cut_half_failure

Topic: combinatorics   Node: dde96535828e

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

On pairs from five ordered positions there are three explicit integral arrays of twice-memberships h,x,z with x≤z, h+z≤2, h decreasing and x,z increasing in the two ordered entries. Only pairs admitting intersection after the corresponding shifts can have h or x positive. On disjoint pairs p,q one has h(p)+h(q)≤2 and x(p)+z(q)≤2. Yet the sum of 2h+x+z exceeds twice the number of pairs plus eight.
-/

open Finset in
theorem kneser_overlap_cut_half_failure :
    let K := (range 5 ×ˢ range 5).filter fun p => p.1 < p.2
    let h (p : ℕ × ℕ) := if p.1 = 0 ∧ p.2 ≤ 2 then 2 else
      if p.1 = 0 ∨ p.2 ≤ 2 then 1 else 0
    let x (p : ℕ × ℕ) := if p.2 = 4 then 1 else 0
    let z (p : ℕ × ℕ) := if p.1 = 0 ∧ p.2 ≤ 2 then 0 else
      if 0 < p.1 ∧ p.2 = 4 then 2 else 1
    let meet (p q : ℕ × ℕ) := p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2
    (∀ p ∈ K, x p ≤ z p ∧ h p + z p ≤ 2 ∧
      (0 < h p → p.1 = 0 ∨ p.2 ≤ 2) ∧ (0 < x p → p.2 = 4 ∨ 2 ≤ p.1) ∧
      ∀ q ∈ K,
        (¬meet p q → h p + h q ≤ 2 ∧ x p + z q ≤ 2) ∧
        (p.1 ≤ q.1 → p.2 ≤ q.2 → h q ≤ h p ∧ x p ≤ x q ∧ z p ≤ z q)) ∧
    (∑ p ∈ K, (2 * h p + x p + z p)) > 2 * (K.card + 4) := by
  decide +kernel
