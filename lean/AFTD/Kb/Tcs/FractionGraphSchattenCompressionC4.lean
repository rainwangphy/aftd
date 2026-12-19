import AFTD.Prelude
import AFTD.Kb.Tcs.CircularDistance
import AFTD.Kb.Tcs.IsOrthogonalProjection
import AFTD.Kb.Tcs.SchattenPower
import AFTD.Kb.Tcs.SchattenPowerSumOrthogonalCompressions

/-!
# fraction_graph_schatten_compression_c4

Topic: quantum   Node: 38e694fc4cd6

Provenance: original. Related work: arXiv:2612.15316

For any dimension d >= 1, real exponent p >= 1, Hermitian d by d complex matrix S, and orthogonal projections Q_i for i in Fin 4 satisfying Q_i S Q_j = 0 whenever circular_distance 4 i j >= 2, the sum of Tr|Q_i S Q_i|^p over i in Fin 4 is at most 2 * Tr|S|^p.
-/

/-- Indefinite Schatten compression bound for the 4-cycle C_4 (OP-3542 partial case q=2, n=4). -/
theorem fraction_graph_schatten_compression_c4
    (d : ℕ) (hd : 1 ≤ d)
    (p : ℝ) (hp : 1 ≤ p)
    (S : Matrix (Fin d) (Fin d) ℂ) (hS : S.IsHermitian)
    (Q : Fin 4 → Matrix (Fin d) (Fin d) ℂ)
    (hQ : ∀ i, is_orthogonal_projection (Q i))
    (h_ortho : ∀ i j, 2 ≤ circular_distance 4 i j → Q i * S * Q j = 0) :
    ∑ i : Fin 4, schatten_power (Q i * S * Q i) p ≤ 2 * schatten_power S p := by
  have pair (i j : Fin 4) (h : 2 ≤ circular_distance 4 i j)
      (g : 2 ≤ circular_distance 4 j i) :
      schatten_power (Q i * S * Q i) p + schatten_power (Q j * S * Q j) p ≤ schatten_power S p := by
    have b := schatten_power_sum_orthogonal_compressions p hp S hS ![Q i,Q j]
      (by intro a; fin_cases a; exact hQ i; exact hQ j)
      (by
        intro a b ne
        fin_cases a <;> fin_cases b
        · exact (ne rfl).elim
        · exact h_ortho i j h
        · exact h_ortho j i g
        · exact (ne rfl).elim)
    exact (Fin.sum_univ_two _).symm.le.trans b
  have a := pair 0 2 (by decide) (by decide)
  have b := pair 1 3 (by decide) (by decide)
  rw [Fin.sum_univ_four]
  linarith
