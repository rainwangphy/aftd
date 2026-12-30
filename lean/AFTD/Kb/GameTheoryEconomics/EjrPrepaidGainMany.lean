import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ejr_prepaid_gain_many

Topic: social_choice   Node: 169634c3cf9f

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. Constructing a zero-price solution to the prepaid high-demand test using seed surplus.

For at least two repairs of sufficient total incidence, t−1 copies of a marked group together with the repairs can pay its seed size and one lost hit per marked fresh voter.
-/

theorem ejr_prepaid_gain_many {a n t w z L v u : ℕ}
    (ht : 4 ≤ t) (hk : (t+1)*n ≤ t*a*(w+z)) (hw : n ≤ a*w)
    (hv : L*(t+1)*n ≤ t*a*v) (hl : 2 ≤ L) (hu : u ≤ w) :
    n*(t-1+L) + a*(z+u) ≤ a*((t-1)*(w+z)+v) := by
  have ht1 : 1 ≤ t := by omega
  have ht2 : 0 ≤ (t : ℤ) - 2 := by omega
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < t by omega)
  zify [ht1] at hk hv hl hu ⊢
  linear_combination ((t : ℤ) - 2) * hk + hv + (n : ℤ) * hl +
    ((t : ℤ) * (a : ℤ)) * hu
