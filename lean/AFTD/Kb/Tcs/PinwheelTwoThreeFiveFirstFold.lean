import AFTD.Prelude

/-!
# pinwheel_two_three_five_first_fold

Topic: algorithms   Node: 90b8efddb0dc

Provenance: helper lemma. Rounding bound and exceptional profile reduction for OP-2742, four-period case; experiments 48453 and 48456.

If d is at least six and w is positive, then density at least 139/120 for teams (2,1), (3,1), (5,1), (d,w) implies that the first rounded team fold has density at least 13/12.
-/

theorem pinwheel_two_three_five_first_fold (d w : ℕ)
    (hd : 6 ≤ d) (hw : 0 < w)
    (hD : (139 : ℝ) / 120 ≤ 1 / 2 + 1 / 3 + 1 / 5 + (w : ℝ) / d) :
    (13 : ℝ) / 12 ≤ 1 / 2 + 1 / 3 + (w : ℝ) / ((d + 1) / 2 : ℕ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hwd : (1 : ℝ) / 8 ≤ (w : ℝ) / d := by linarith
  have hmul : (d : ℝ) ≤ 8 * w := by
    have h := (le_div_iff₀ hdR).mp hwd
    linarith
  have hnat : d ≤ 8 * w := by exact_mod_cast hmul
  have hq : (d + 1) / 2 ≤ 4 * w := by omega
  have hqpos : 0 < (d + 1) / 2 := by omega
  have hqR : (0 : ℝ) < ((d + 1) / 2 : ℕ) := by exact_mod_cast hqpos
  have hqle : (((d + 1) / 2 : ℕ) : ℝ) ≤ 4 * w := by exact_mod_cast hq
  have hratio : (1 : ℝ) / 4 ≤ (w : ℝ) / ((d + 1) / 2 : ℕ) := by
    apply (le_div_iff₀ hqR).2
    linarith
  linarith
