import AFTD.Prelude

/-!
# ejr_reserved_group_rate

Topic: social_choice   Node: fe7de5c38cdd

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. Reserving seats for disjoint groups in the monotone core construction for all prefix sizes.

For b at least q and n positive, a block of b voters buying up to d common names at rate b/n can also pay for each voter's residual entitlement above d at rate q/n. The price per extra vote is 1/q.
-/

theorem ejr_reserved_group_rate {k n q b d : ℕ} (hn : 0 < n) (h : q ≤ b) :
    n * q * min (k*b/n) d + b * (n * (k*q/n-d)) ≤ b * (k*q) := by
  by_cases eq : d ≤ k*q/n
  · have t : n*q*min (k*b/n) d ≤ n*b*d :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (min_le_right _ _)
    calc
      _ ≤ n*b*d + b*(n*(k*q/n-d)) := Nat.add_le_add_right t _
      _ = b*(n*(d+(k*q/n-d))) := by ring
      _ ≤ b*(k*q) := by
        rw [Nat.add_sub_of_le eq,Nat.mul_comm n]
        exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  · rw [Nat.sub_eq_zero_of_le (lt_of_not_ge eq).le,mul_zero,mul_zero,add_zero]
    have t : min (k*b/n) d * n ≤ k*b :=
      (Nat.le_div_iff_mul_le hn).mp (min_le_left _ _)
    calc
      _ = (min (k*b/n) d*n)*q := by ring
      _ ≤ (k*b)*q := Nat.mul_le_mul_right _ t
      _ = b*(k*q) := by ring
