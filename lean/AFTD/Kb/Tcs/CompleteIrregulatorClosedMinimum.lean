import AFTD.Prelude
import AFTD.Kb.Tcs.CompleteIrregulatorFeasible
import AFTD.Kb.Tcs.CompleteIrregulatorTwoCoordinates
import AFTD.Kb.Tcs.CompleteIrregulatorWeightBound
import AFTD.Kb.Tcs.CompleteIrregulatorRoundedPair
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# complete_irregulator_closed_minimum

Topic: graphs   Node: 222da01bc704

Provenance: original. Related work: OP-4228, arXiv:2612.33060, Section 9. This evaluates the arithmetic minimum in Theorem 1 for D>2t and supplies a two-coordinate witness that excludes its extra deletion.

Let t, D and B be natural numbers with t ≥ 1, D > 2t and B congruent to tD modulo 2. Put R = floor(sqrt(4(tD+(2t−1)(t−1))−1)) and m = floor((B+R+1−3(t−1))/2), using natural number subtraction. For every natural q satisfying complete_irregulator_feasible t D q (feasibility allows any finite tail after the first two coordinates), m ≤ floor((B+q+1)/2). Moreover there are natural numbers x and y with y positive, tD + (x+2y) + x² + y² ≤ 2t(x+y) + (x+y)² and B + (x+2y) = 2m.
-/

theorem complete_irregulator_closed_minimum (t D B : ℕ) (ht : 1 ≤ t) (hd : 2 * t < D)
    (hb : B % 2 = t * D % 2) :
    let m := (B + Nat.sqrt (4 * (t * D + (2 * t - 1) * (t - 1)) - 1) + 1 - 3 * (t - 1)) / 2
    (∀ q, complete_irregulator_feasible t D q → m ≤ (B + q + 1) / 2) ∧
      ∃ x y : ℕ, 0 < y ∧ t * D + (x + 2 * y) + x ^ 2 + y ^ 2 ≤
        2 * t * (x + y) + (x + y) ^ 2 ∧ B + (x + 2 * y) = 2 * m := by
  intro m
  constructor
  · intro q hf
    have := complete_irregulator_weight_bound ht hf
    unfold m
    omega
  · let R := Nat.sqrt (4 * (t * D + (2 * t - 1) * (t - 1)) - 1)
    have hR : t + 2 + 3 * (t - 1) ≤ R := by
      unfold R
      rw [Nat.le_sqrt']
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ht
      rw [show 1+r-1=r by omega, show 2*(1+r)-1=1+2*r by omega]
      have h : (1 + r + 2 + 3 * r)^2 + 1 ≤ 4 * ((1 + r) * D + (1 + 2 * r) * r) := by
        nlinarith only [Nat.mul_le_mul_left (1+r) (show 2*(1+r)+1 ≤ D by omega)]
      omega
    let q := 2 * m - B
    have hm : 2 * m = B + q ∧ t + 2 ≤ q ∧ R ≤ q + 3 * (t - 1) := by
      change t + 2 + 3 * (t - 1) ≤ Nat.sqrt _ at hR
      unfold q m R
      omega
    obtain ⟨y,hy,hyq,h⟩ := complete_irregulator_rounded_pair ht hm.2.1 (by omega : q % 2 = t * D % 2) hm.2.2
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hyq
    refine ⟨x,y,hy,?_,by omega⟩
    rw [hx] at h
    nlinarith only [h]
