import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# complete_irregulator_rounded_pair

Topic: graphs   Node: 0902e1834f51

Provenance: helper lemma. Helper for the closed formula in OP-4228, arXiv:2612.33060, Section 9.

Suppose t, D and q are natural numbers, t ≥ 1 and q ≥ t+2, and q has the parity of tD. If the integer square root of 4(tD+(2t−1)(t−1))−1 is at most q+3(t−1), then some positive natural v has 2v ≤ q and tD + q + 2tv + 4v² ≤ 2tq + 2qv.
-/

theorem complete_irregulator_rounded_pair {t D q : ℕ} (ht : 1 ≤ t) (hq : t + 2 ≤ q)
    (hp : q % 2 = t * D % 2)
    (hw : Nat.sqrt (4 * (t * D + (2 * t - 1) * (t - 1)) - 1) ≤ q + 3 * (t - 1)) :
    ∃ v : ℕ, 0 < v ∧ 2 * v ≤ q ∧ t * D + q + 2 * t * v + 4 * v ^ 2 ≤ 2 * t * q + 2 * q * v := by
  let v := (q + 2 - t) / 4
  have hv : t + 4*v ≤ q + 2 ∧ q ≤ t + 4*v + 2 := by unfold v; omega
  refine ⟨v, by unfold v; omega, by unfold v; omega, ?_⟩
  have hsq : q^2 + (t+4*v)^2 ≤ 2*q*(t+4*v) + 4 := by
    rcases le_total q (t+4*v) with le|le
    · obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le le
      rw [ha]
      have : a ≤ 2 := by omega
      nlinarith only [Nat.pow_le_pow_left this 2]
    · obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le le
      rw [ha]
      have : a ≤ 2 := by omega
      nlinarith only [Nat.pow_le_pow_left this 2]
  have hcont : 4 * (t*D + (2*t-1)*(t-1)) ≤ (q+3*(t-1)+1)^2 := by
    have hx := Nat.sqrt_lt'.mp (Nat.lt_succ_of_le hw)
    rw [Nat.succ_eq_add_one] at hx
    omega
  have hnear : t*D + q + 2*t*v + 4*v^2 ≤ 2*t*q + 2*q*v + 1 := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le ht
    rw [hr, show 1+r-1=r by omega, show 2*(1+r)-1=1+2*r by omega] at hcont
    rw [hr] at hsq ⊢
    nlinarith only [hcont,hsq]
  simp only [mul_assoc] at hnear ⊢
  omega
