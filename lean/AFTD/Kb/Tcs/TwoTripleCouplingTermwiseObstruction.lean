import AFTD.Prelude

/-!
# two_triple_coupling_termwise_obstruction

Topic: combinatorics   Node: fa315dd7805d

Provenance: helper lemma. Linear obstruction to a uniform-marginal coupling approach toward arXiv:2612.00371, Conjecture 8.2.

In a three-by-three joint distribution with uniform row marginals and a uniform first-column marginal, if each of the four entries outside the first row and first column is at most 1/9, then the probability of the first row or column is at least 5/9. Hence it cannot be at most C/3 for any C below 5/3.
-/

theorem two_triple_coupling_termwise_obstruction
    (C a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ)
    (hC : C < (5:ℝ)/3)
    (row0 : a00 + a01 + a02 = (1:ℝ)/3)
    (row1 : a10 + a11 + a12 = (1:ℝ)/3)
    (row2 : a20 + a21 + a22 = (1:ℝ)/3)
    (col0 : a00 + a10 + a20 = (1:ℝ)/3)
    (h11 : a11 ≤ (1:ℝ)/9) (h12 : a12 ≤ (1:ℝ)/9)
    (h21 : a21 ≤ (1:ℝ)/9) (h22 : a22 ≤ (1:ℝ)/9)
    (common : (2:ℝ)/3 - a00 ≤ C/3) : False := by
  linarith
