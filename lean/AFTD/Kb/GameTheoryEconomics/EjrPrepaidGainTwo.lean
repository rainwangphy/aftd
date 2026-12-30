import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ejr_prepaid_gain_two

Topic: social_choice   Node: bbaab704331d

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. Constructing a zero-price solution to the prepaid high-demand test using seed surplus.

For two claims with overlap at most 2/t of the first fresh part, their t−1 copies each allow a charge for the seed and t−2 wasted hits on the overlap.
-/

theorem ejr_prepaid_gain_two {a n t w z g o : ℕ}
    (ht : 4 ≤ t) (hk : (t+1)*n ≤ t*a*(w+z)) (hw : n ≤ a*w)
    (hg : (t+1)*n ≤ t*a*g) (ho : t*o ≤ 2*w) :
    n*(2*(t-1)) + a*(z+(t-2)*o) ≤ a*((t-1)*(w+z+g)) := by
  have ht1 : 1 ≤ t := by omega
  have ht2 : 2 ≤ t := by omega
  have ht1' : 0 ≤ (t : ℤ) - 1 := by omega
  have ht2' : 0 ≤ (t : ℤ) - 2 := by omega
  have ht3 : 0 ≤ (t : ℤ) - 3 := by omega
  have ht4 : 0 ≤ (t : ℤ) - 4 := by omega
  have hn : 0 ≤ (n : ℤ) := by omega
  have hz : 0 ≤ (z : ℤ) := by omega
  have ht0 : 0 < t := by omega
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos ht0 ht0)
  zify [ht1, ht2] at hk hg ho ⊢
  linear_combination ((t : ℤ) * ((t : ℤ) - 3) + 4) * hk +
    (t : ℤ) * ((t : ℤ) - 1) * hg +
    (t : ℤ) * ((t : ℤ) - 2) * (a : ℤ) * ho +
    4 * hn + (t : ℤ) * ((t : ℤ) - 4) * (a : ℤ) * hz
