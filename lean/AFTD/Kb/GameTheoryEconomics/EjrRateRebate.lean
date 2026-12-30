import AFTD.Prelude

/-!
# ejr_rate_rebate

Topic: social_choice   Node: 2d1d99b035bf

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Q2. All-prefix EJR rankings via nested individual supplements and disjoint common approvals. Compare arXiv:2302.01989 Proposition 8 and arXiv:2612.35194 pp. 2–3.

If h approvals cover min(d,floor(kq/n)), the approvals credited above d and capped at the faster entitlement, plus q times the individual shortfall, fit within the faster entitlement above d.
-/

theorem ejr_rate_rebate {n q k h d : ℕ} (hn : 0<n) (hq : 0<q)
    (paid : min d (k*q/n) ≤ h) :
    (min (k*q/n) h - d) + (k/n-h)*q ≤ k*q/n - d := by
  by_cases small : h < k/n
  · have b : k/n*q ≤ k*q/n := by
      apply (Nat.le_div_iff_mul_le hn).mpr
      rw [mul_right_comm]
      exact Nat.mul_le_mul_right q (Nat.div_mul_le_self _ _)
    have e := Nat.mul_le_mul_left (k/n) hq
    have f := Nat.mul_le_mul_left h hq
    rw [Nat.sub_mul]
    omega
  · rw [Nat.sub_eq_zero_of_le (le_of_not_gt small),zero_mul,add_zero]
    exact Nat.sub_le_sub_right (min_le_left _ _) _
