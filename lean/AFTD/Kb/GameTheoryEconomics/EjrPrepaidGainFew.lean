import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ejr_prepaid_gain_few

Topic: social_choice   Node: 4ff304e6a25f

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. Constructing a zero-price solution to the prepaid high-demand test using seed surplus.

For at most one repair, paying at most half of its total incidence as loss still funds the repairs, t−1 marked copies and the marked seed size.
-/

theorem ejr_prepaid_gain_few {a n t w z L v u : ℕ}
    (ht : 4 ≤ t) (hk : (t+1)*n ≤ t*a*(w+z)) (hw : n ≤ a*w)
    (hv : L*(t+1)*n ≤ t*a*v) (hl : L ≤ 1) (hu : 2*u ≤ v) :
    n*(t-1+L) + a*(z+u) ≤ a*((t-1)*(w+z)+v) := by
  have ht1 : 1 ≤ t := by omega
  have ht1' : 0 ≤ (t : ℤ) - 1 := by omega
  have ht2 : 0 ≤ (t : ℤ) - 2 := by omega
  have ht3 : 0 ≤ (t : ℤ) - 3 := by omega
  have hn : 0 ≤ (n : ℤ) := by omega
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2*t by omega)
  zify [ht1] at hk hw hv hl hu ⊢
  linear_combination 2 * ((t : ℤ) - 2) * hk + 2 * (t : ℤ) * hw + hv +
    ((t : ℤ) - 1) * (n : ℤ) * hl + (t : ℤ) * (a : ℤ) * hu +
    ((t : ℤ) - 3) * hn
