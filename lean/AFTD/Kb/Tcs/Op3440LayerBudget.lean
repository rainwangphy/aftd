import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op3440_layer_budget

Topic: graphs   Node: 2b8846a6e7d7

Provenance: helper lemma. For OP-3440, arXiv:2612.14683, Conjecture 1. Extend op3440_mixed_intersection_graded_set to arbitrary integral endpoint scores.

For integer counts a≥2, b+2h+2≤2a, r≤m, ak≤m+(a−1)r, suppose 2a times the positive part of k−dᵢ is at most apᵢ+2(m−r) at each of h levels. Then c≥2m+br+∑pᵢ implies c+2∑dᵢ ≥ (b+2h+2)k.
-/

theorem op3440_layer_budget (a b h m r k c : ℕ) (d p : ℕ → ℕ)
    (ha : 2 ≤ a) (hs : b+2*h+2 ≤ 2*a) (hr : r ≤ m)
    (h0 : a*k ≤ m + r*(a-1))
    (hl : ∀ i ∈ Finset.range h, 2*a*(k-d i) ≤ a*p i+2*(m-r))
    (hc : 2*m + b*r + ∑ i ∈ Finset.range h, p i ≤ c) :
    (b+2*h+2)*k ≤ c + 2 * ∑ i ∈ Finset.range h, d i := by
  have he : ∀ i ∈ Finset.range h, 2*a*k ≤ a*p i+2*(m-r)+2*a*d i := by
    intro i hi
    have h1 := Nat.mul_le_mul_left (2*a) (show k ≤ k-d i + d i by omega)
    rw [Nat.mul_add] at h1
    exact h1.trans (Nat.add_le_add_right (hl i hi) _)
  have hh := Finset.sum_le_sum he
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum _ p a,← Finset.mul_sum _ d (2*a),
    Finset.sum_const,Finset.sum_const,Finset.card_range,smul_eq_mul,smul_eq_mul] at hh
  have h1 : a*k ≤ a*r+(m-r) := by
    have h2 : a = a-1+1 := by omega
    have h3 : m = m-r+r := by omega
    nlinarith only [h0,h3,congrArg (· * r) h2]
  have h2 := Nat.mul_le_mul_left (b+2) h1
  have h3 := Nat.mul_le_mul_right (m-r) hs
  have h4 := Nat.mul_le_mul_left a hc
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a by omega)
  have h5 : m = m-r+r := by omega
  linarith only [hh,h2,h3,h4,congrArg (a * ·) h5]
