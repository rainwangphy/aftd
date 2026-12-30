import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# kneser_overlap_walk_ratio

Topic: combinatorics   Node: ece892fb1b06

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Walk reduction for the case of one completely covered point. Tested the class bound in experiment 94490.

Let 0<m≤n and let z and the two numerator and denominator counts be natural. If 2ma₁≤b₁(m−z) and b₂(n−z)≤2na₂ in integer arithmetic then a₁b₂≤a₂b₁.
-/

theorem kneser_overlap_walk_ratio {m n z a₁ b₁ a₂ b₂ : ℕ}
    (hm : 0 < m) (mn : m ≤ n)
    (left : 2 * (m : ℤ) * a₁ ≤ b₁ * ((m : ℤ)-z))
    (right : b₂ * ((n : ℤ)-z) ≤ 2 * (n : ℤ) * a₂) :
    a₁ * b₂ ≤ a₂ * b₁ := by
  have mm : (0 : ℤ) < m := by omega
  have nn : (0 : ℤ) < n := by omega
  have gap : (n : ℤ) * ((m : ℤ)-z) ≤ m * ((n : ℤ)-z) := by
    nlinarith only [mul_le_mul_of_nonneg_right (show (m : ℤ) ≤ n by omega)
      (Int.natCast_nonneg z)]
  have a := mul_le_mul_of_nonneg_right left
    (show (0 : ℤ) ≤ n * (b₂ : ℤ) by positivity)
  have b' := mul_le_mul_of_nonneg_right right
    (show (0 : ℤ) ≤ m * (b₁ : ℤ) by positivity)
  have c' := mul_le_mul_of_nonneg_right gap
    (show (0 : ℤ) ≤ b₁ * (b₂ : ℤ) by positivity)
  have ans : (a₁ : ℤ) * b₂ ≤ a₂ * (b₁ : ℤ) := by
    apply le_of_mul_le_mul_left _ (show (0 : ℤ) < 2*m*n by positivity)
    linarith only [a,b',c']
  exact_mod_cast ans
