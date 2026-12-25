import AFTD.Prelude

/-!
# mr_grid_char2_four_cycle_exponent

Topic: information   Node: ab1bd81b2707

Provenance: formalization of a published result. Source: scout/2612-39280-an-unbounded-characteristic-gap-for-maximally-recoverable-g.md:190

The four-cycle lower bound exponent $1/\log_2 \Gamma_{2,4} = 1/H_2(1/4) \approx 1.2326229$ in characteristic 2, given by $\log 2 / \mathrm{binEntropy}(1/4)$.
-/

/-- The four-cycle lower-bound exponent 1 / log_2(Gamma_{2,4}) = 1 / H_2(1/4) in characteristic 2. -/
noncomputable def mr_grid_char2_four_cycle_exponent : ℝ :=
  Real.log 2 / Real.binEntropy (1 / 4)
