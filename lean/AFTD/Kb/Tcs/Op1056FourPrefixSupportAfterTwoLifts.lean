import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op1056_four_prefix_support_after_two_lifts

Topic: combinatorics   Node: aa05dc22b6f5

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Conjecture 5.6 and Section 5.2. Establish the third lift directly, then expand the binomial coefficient at the next lift.

If the nonnegative integer deficits A,B,C,D are nondecreasing and s is at least three, binomial(s+2,s) times A plus (s+1) times B plus C is at most 2 raised to (s-1) times the sum A+B+C+D.
-/

theorem op1056_four_prefix_support_after_two_lifts (A B C D s : ℕ)
    (hAB : A ≤ B) (hBC : B ≤ C) (hCD : C ≤ D) (hs : 3 ≤ s) :
    (s+2).choose s*A + (s+1)*B + C ≤ 2^(s-1)*(A+B+C+D) := by
  have base : (3+2).choose 3*A + (3+1)*B + C ≤ 2^(3-1)*(A+B+C+D) := by change 10*A+4*B+C ≤ 4*(A+B+C+D); omega
  induction s,hs using Nat.le_induction with
  | base => exact base
  | succ s hs ih =>
    have ch : (s+3).choose (s+1)=(s+2).choose s+(s+2) := by
      rw [Nat.choose_succ_succ,Nat.choose_succ_self_right]
    have hc : s+3 ≤ (s+2).choose s := by
      rw [Nat.choose_symm_of_eq_add (show s+2=s+2 by rfl),Nat.choose_two_right]
      have e : s+2-1=s+1 := by omega
      rw [e]
      apply (Nat.le_div_iff_mul_le (by decide)).mpr
      nlinarith
    change (s+3).choose (s+1)*A+(s+2)*B+C ≤ 2^(s+1-1)*(A+B+C+D)
    rw [ch,show s+1-1=(s-1)+1 by omega,pow_succ]
    nlinarith [Nat.mul_le_mul_right A hc]
