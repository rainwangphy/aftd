import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_triangle_promotion_loss

Topic: social_choice   Node: c32cc6bdb09e

Provenance: helper lemma. IN-3440, OP-22. Approval rankings, arXiv:2007.01795 §7.1 Q2. Price obstruction in experiment 92920. Take a triangle of supports with each pair sharing a fresh group of size x and each support containing a private group of two previously double-represented voters. A flat price of (t−1)/t on each fresh incidence, one on each seeded incidence and 1/t extra per covered fresh voter fails. The actual clipped budget succeeds with no residual singles. This is solely a limitation of the pricing scheme.

For every integer t≥3 put x=t(t+2), Q=2t(t+1). Take three counts i,j,k between zero and t−1, each pair summing to at most t+1. Require each count to equal t−1 or belong to a pair summing to t+1. For all nonnegative promotion and coverage counts P,C with PQ≤C≤3x and C≤2Px the price (i+j+k)(2x(t−1)+2t)+C is strictly below (i+j+k)Qt. Yet counts t−1,2,2 satisfy the conditions and the sum of x times each pair sum truncated at t, plus twice the count total, is at least Q times the count total.
-/

theorem ejr_triangle_promotion_loss (t : ℕ) (ht : 3 ≤ t) :
    let x := t*(t+2)
    let Q := 2*t*(t+1)
    let hit := fun i j k : ℕ => i=t-1 ∨ i+j=t+1 ∨ i+k=t+1
    let ready := fun i j k : ℕ =>
      i ≤ t-1 ∧ j ≤ t-1 ∧ k ≤ t-1 ∧ i+j ≤ t+1 ∧ i+k ≤ t+1 ∧ j+k ≤ t+1 ∧
      hit i j k ∧ hit j i k ∧ hit k i j
    (∀ i j k P C : ℕ, ready i j k → P*Q ≤ C → C ≤ 3*x → C ≤ P*(2*x) →
      (i+j+k)*(2*x*(t-1)+2*t) + C < (i+j+k)*Q*t) ∧
    ready (t-1) 2 2 ∧
    Q*((t-1)+2+2) ≤ x*(min t ((t-1)+2)+min t ((t-1)+2)+min t (2+2)) +
      2*((t-1)+2+2) := by
  dsimp only
  have sub : t-1+1 = t := by omega
  constructor
  · intro i j k P C r pq cu cp
    obtain ⟨hi,hj,hk,ij,ik,jk,fi,fj,fk⟩ := r
    have low : t+3 ≤ i+j+k := by
      rcases fi with h|h|h <;> rcases fj with g|g|g <;> rcases fk with e|e|e <;> omega
    have pp : P ≤ 1 := by
      by_contra! bad
      have z := Nat.mul_le_mul_right (2*t*(t+1)) (show 2 ≤ P by omega)
      have pos := Nat.mul_lt_mul_of_pos_left (show 2 < t by omega) (show 0 < t by omega)
      nlinarith only [z,pq,cu,pos]
    have small := Nat.mul_le_mul_right (2*(t*(t+2))) pp
    have gap := Nat.mul_lt_mul_of_pos_left (show t+2 < i+j+k by omega) (show 0 < 2*t by omega)
    have eq : 2*(t*(t+2))*(t-1)+2*t+2*t = 2*t*(t+1)*t := by
      have e := congrArg (fun z : ℕ => 2*(t*(t+2))*z) sub
      nlinarith only [e]
    have q := congrArg (fun z : ℕ => (i+j+k)*z) eq
    nlinarith only [q,cp,small,gap]
  have e : min t (t-1+2) = t := by omega
  refine ⟨by omega,?_⟩
  rw [e,show t-1+2+2=t+3 by omega]
  by_cases a : t=3
  · subst t; decide
  rw [show min t (2+2) = 4 by omega]
  nlinarith
