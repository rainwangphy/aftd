import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# integer_box_parallel_chords_oriented_gap

Topic: elementary_number_theory   Node: 56074d277b06

Provenance: helper lemma. arXiv:2610.16562, Conjecture 1 (supporting geometry)

Two distinct parallel non-axis lattice chords inside a square have a triangle of twice area at most the square area minus its side length, in a normalized coordinate orientation.
-/

theorem integer_box_parallel_chords_oriented_gap
    (L ax ay cx cy P Q R S : ℤ)
    (hL : 0 ≤ L) (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (hR : 1 ≤ R) (hS : 1 ≤ S)
    (hax : 0 ≤ ax) (hay : 0 ≤ ay) (hcx : 0 ≤ cx) (hcy : 0 ≤ cy)
    (hbx : ax + P ≤ L) (hby : ay + Q ≤ L)
    (hdx : cx + R ≤ L) (hdy : cy + S ≤ L)
    (hpar : P * S = Q * R) :
    |Q * (cx-ax) - P * (cy-ay)| ≤ L^2 - L := by
  have hPL : P ≤ L := by omega
  have hQL : Q ≤ L := by omega
  have hQR : Q * R ≥ Q := by nlinarith [mul_nonneg (show 0 ≤ Q by omega) (show 0 ≤ R-1 by omega)]
  have hPS : P * S ≥ P := by nlinarith [mul_nonneg (show 0 ≤ P by omega) (show 0 ≤ S-1 by omega)]
  have hdef : L ≤ (L-P)*(L-Q)+P*S := by
    by_cases hPQ : P ≤ Q
    · by_cases hQL' : Q = L
      · nlinarith
      · have hprod : 0 ≤ (L-Q)*(L-P-1) := mul_nonneg (by omega) (by omega)
        nlinarith
    · by_cases hPL' : P = L
      · nlinarith
      · have hprod : 0 ≤ (L-P)*(L-Q-1) := mul_nonneg (by omega) (by omega)
        nlinarith
  have hupper : Q * (cx-ax) - P * (cy-ay) ≤ L*(P+Q)-P*Q-P*S := by
    have h1 : 0 ≤ Q * (L-R-cx) := mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ Q * ax := mul_nonneg (by omega) (by omega)
    have h3 : 0 ≤ P * cy := mul_nonneg (by omega) (by omega)
    have h4 : 0 ≤ P * (L-Q-ay) := mul_nonneg (by omega) (by omega)
    nlinarith
  have hlower : -(Q * (cx-ax) - P * (cy-ay)) ≤ L*(P+Q)-P*Q-P*S := by
    have h1 : 0 ≤ Q * (L-P-ax) := mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ Q * cx := mul_nonneg (by omega) (by omega)
    have h3 : 0 ≤ P * ay := mul_nonneg (by omega) (by omega)
    have h4 : 0 ≤ P * (L-S-cy) := mul_nonneg (by omega) (by omega)
    nlinarith
  rw [abs_le]
  constructor <;> nlinarith
