import AFTD.Prelude

/-!
# ejr_triangle_cap_counts

Topic: social_choice   Node: e6f351304ca3

Provenance: helper lemma. IN-3506, OP-22, arXiv:2007.01795 §7.1 Q2. Counting obstruction to imposing zero overflow in the two-price test on a tight triangle with two private seeds per edge, quota 2tl and fresh vertex size l(t+1)−1. This concerns a restricted certificate only.

Let t and l be natural numbers with t at least four and l greater than t+1. Consider nonnegative integer counts a,b,c each at most t−1. Suppose (a+b+c)(l−1)≤tl+l−1. Suppose a=t−1 or a+b≥t+1 or a+c≥t+1. Suppose also b=t−1 or a+b≥t+1 or b+c≥t, and c=t−1 or a+c≥t+1 or b+c≥t. These conditions are inconsistent.
-/

theorem ejr_triangle_cap_counts {t l a b c : Nat}
    (ht : 4 ≤ t) (hl : t+1 < l)
    (budget : (a+b+c)*(l-1) ≤ t*l+(l-1))
    (acap : a+1 ≤ t) (bcap : b+1 ≤ t) (ccap : c+1 ≤ t)
    (A : t ≤ a+1 ∨ t+1 ≤ a+b ∨ t+1 ≤ a+c)
    (B : t ≤ b+1 ∨ t+1 ≤ a+b ∨ t ≤ b+c)
    (C : t ≤ c+1 ∨ t+1 ≤ a+c ∨ t ≤ b+c) : False := by
  have bound : a+b+c ≤ t+1 := by
    apply Nat.le_of_not_gt
    intro bad
    have h := Nat.mul_le_mul_right (l-1) (show t+2 ≤ a+b+c by omega)
    have id : t*l = t*(l-1)+t := by
      calc
        _ = t*((l-1)+1) := congrArg (t * ·) (by omega)
        _ = _ := Nat.mul_succ _ _
    rw [Nat.add_mul, Nat.mul_comm 2] at h
    omega
  omega
