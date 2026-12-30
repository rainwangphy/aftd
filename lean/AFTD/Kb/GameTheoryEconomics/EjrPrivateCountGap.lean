import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_private_count_gap

Topic: social_choice   Node: 78ed5179bfc0

Provenance: helper lemma. IN-3440, OP-22. Approval rankings, arXiv:2007.01795 §7.1 Q2. IN-3440 experiment 92999 extends the counting obstruction in ejr_frozen_high_shortfall to arbitrary integral ratios t≥4. The arithmetic compares a fixed t copies of N private supports with t−1 copies and a different continuation. See the campaign packing note for the incidence argument. Only the numerical implications are asserted here.

For t≥4 write m=t−1, n=8t, N=mn, Q=16t⁴, d=4t², w=Q+16t³−d and y=w−2. For nonnegative private, bulk and singleton purchase counts r,b,k assume N≤r+b and N≤r whenever k<t. Then the bill (Nt+r+b+k)Q strictly exceeds the allowance N(tw+md)+min((n+b)(d+t),N(d+t))+2m(d+1)+min(m,k)y. In contrast (Nt+t)Q is at most N(mw+md+(w−t)+(d+t))+my.
-/

theorem ejr_private_count_gap (t : ℕ) (ht : 4 ≤ t) :
    let m := t-1
    let n := 8*t
    let N := m*n
    let Q := 16*t^4
    let d := 4*t^2
    let w := Q + 16*t^3 - d
    let y := w-2
    (∀ r b k : ℕ, N ≤ r+b → (k<t → N≤r) →
      N*(t*w+m*d) + min ((n+b)*(d+t)) (N*(d+t)) + 2*m*(d+1) + min m k*y <
        (N*t+r+b+k)*Q) ∧
    (N*t+t)*Q ≤ N*(m*w+m*d+(w-t)+(d+t)) + m*y := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ht
  let t := 4+a
  let m := 3+a
  let n := 8*t
  let N := m*n
  let Q := 16*t^4
  let d := 4*t^2
  let e := 16*a^3+188*a^2+736*a+958
  let y := Q+e
  let w := y+2
  have eq : w+d = Q+16*t^3 := by unfold w y e Q d t; ring
  dsimp only
  rw [show 4+a-1=m by unfold m; omega,show 16*(4+a)^4+16*(4+a)^3-4*(4+a)^2=w by
        change Q+16*t^3-d=w
        omega,show w-2=y by unfold w; omega]
  have lt : 0 < t := by unfold t; omega
  have large : d+t ≤ Q := by
    unfold d Q
    have tt : t ≤ t^2 := by nlinarith
    have sq : t^2 ≤ t^4 := by nlinarith [show 1 ≤ t^2 by omega]
    omega
  constructor
  · intro r b k needs low
    change N*(t*w+m*d)+min ((n+b)*(d+t)) (N*(d+t))+2*m*(d+1)+min m k*y <
      (N*t+r+b+k)*Q
    change N ≤ r+b at needs
    change k<t → N≤r at low
    have cap := Nat.mul_le_mul_right y (min_le_left m k)
    by_cases small : k<t
    · have base : N*(t*w+m*d)+n*(d+t)+2*m*(d+1)+m*e < (N*t+N)*Q := by
        have z : 0 < 4*t^2*(4*a^2+19*a+11) := by positivity
        have E : N*(t*w+m*d)+n*(d+t)+2*m*(d+1)+m*e +
            4*t^2*(4*a^2+19*a+11) = (N*t+N)*Q := by
          unfold N m n w y e Q d t
          ring
        omega
      have bk := Nat.mul_le_mul_left b large
      have cb := min_le_left ((n+b)*(d+t)) (N*(d+t))
      rw [Nat.add_mul n b] at cb
      have per := Nat.mul_le_mul_right e (show k ≤ m by unfold t at small; unfold m; omega)
      have re := Nat.mul_le_mul_right Q (low small)
      rw [min_eq_right (show k ≤ m by unfold t at small; unfold m; omega),
        show k*y=k*Q+k*e by unfold y; ring]
      rw [Nat.add_mul (N*t+r+b) k, Nat.add_mul (N*t+r) b, Nat.add_mul (N*t) r, Nat.add_mul n b]
      rw [Nat.add_mul (N*t) N] at base
      omega
    have base : N*(t*w+m*d)+N*(d+t)+2*m*(d+1)+m*y < (N*t+N+t)*Q := by
      have z : 0 < 4*t^2*(t+3) := by positivity
      have E : N*(t*w+m*d)+N*(d+t)+2*m*(d+1)+m*y+4*t^2*(t+3) =
          (N*t+N+t)*Q := by
        unfold N m n w y e Q d t
        ring
      omega
    have cb := min_le_right ((n+b)*(d+t)) (N*(d+t))
    have largeK : t ≤ k := Nat.le_of_not_gt small
    have count : N*t+N+t ≤ N*t+r+b+k := by omega
    have cost := Nat.mul_le_mul_right Q count
    omega
  change (N*t+t)*Q ≤ N*(m*w+m*d+(w-t)+(d+t)) + m*y
  have tw : t ≤ w := by unfold w y; omega
  have E : m*w+m*d+(w-t)+(d+t) = (t+1)*Q := by
    have z : m*w+m*d+w+d = (t+1)*Q := by
      unfold m w y e Q d t
      ring
    omega
  rw [E,← Nat.mul_assoc N (t+1) Q]
  have : t ≤ N := by
    unfold N n m
    nlinarith
  have step : N*t+t ≤ N*(t+1) := by rw [Nat.mul_add N t 1,mul_one]; omega
  exact le_trans (Nat.mul_le_mul_right Q step) (Nat.le_add_right _ _)
