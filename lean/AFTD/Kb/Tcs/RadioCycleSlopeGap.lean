import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# radio_cycle_slope_gap

Topic: graphs   Node: 81dd15d71864

Provenance: helper lemma. IN-3653, OP-385. Helper for multi_radio_cycle_eventual_upper, arXiv:2610.25863 Conjecture 2. The construction extends the periodic path labels in Proposition 4.4 using the spare-label sweep of experiments 95288 and 95423, replayed in 95540.

For positive k, put Q equal to the ceiling of (k+1) squared divided by two. Use slope d=k for odd k and k+1 for even k. At any forward distance h between 1 and k, the residue dh modulo Q is at least k+1−h from either end of the interval [0,Q].
-/

theorem radio_cycle_slope_gap (k : ℕ) (hk : 1 ≤ k) :
    let Q := ((k + 1)^2 + 1) / 2
    let d := k + (k+1)%2
    ∀ h : ℕ, 1 ≤ h → h ≤ k →
      k + 1 ≤ d * h % Q + h ∧ d * h % Q + (k + 1) ≤ Q + h := by
  intro Q d h hh hhk
  let t := (k+1)/2
  have ht : 2*t + (k+1)%2 = k+1 := by unfold t; omega
  have hd : d = k + (k+1)%2 := rfl
  have scale : (k+1)^2 + 2*t + (k+1)%2 = 2*(d*t+(k+1)) := by
    rcases (show (k+1)%2 = 0 ∨ (k+1)%2 = 1 by omega) with hp|hp
    · have e : k+1 = 2*t := by omega
      have f : d+1 = 2*t := by omega
      have g : (d+1)*t = 2*t*t := by rw [f]
      rw [hp, e]
      linarith only [g]
    · have e : k+1 = 2*t+1 := by omega
      have f : d = 2*t+1 := by omega
      rw [hp, e, f]
      ring
  have key : Q+t = d*t+(k+1) := by unfold Q; omega
  have slope (a b : ℕ) (hab : a ≤ b) : d*a+b ≤ d*b+a := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    have : c ≤ d*c := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right c (show 1 ≤ d by omega)
    rw [Nat.mul_add]
    omega
  by_cases small : h ≤ t
  · have up := slope h t small
    have lo := Nat.mul_le_mul_left d hh
    rw [Nat.mul_one] at lo
    rw [Nat.mod_eq_of_lt (show d*h < Q by omega)]
    omega
  · have lo := Nat.mul_le_mul_left d (show t+1 ≤ h by omega)
    rw [Nat.mul_add, Nat.mul_one] at lo
    have up := slope h (2*t) (by omega)
    rw [show d*(2*t) = 2*(d*t) by ring] at up
    rw [Nat.mod_eq_sub_mod (show Q ≤ d*h by omega),
        Nat.mod_eq_of_lt (show d*h-Q < Q by omega)]
    omega
