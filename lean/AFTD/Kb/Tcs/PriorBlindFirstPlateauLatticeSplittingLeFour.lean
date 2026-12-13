import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue
import AFTD.Kb.Tcs.PriorBlindContentionFirstFourOrderPlateau
import AFTD.Kb.Tcs.PriorBlindUniformContentionShortfallLeHalfAdd
import AFTD.Kb.Tcs.PriorBlindPoissonSquareOptimum
import AFTD.Kb.Tcs.PriorBlindFirstPlateauLatticeErrorLeFour

/-!
# prior_blind_first_plateau_lattice_splitting_le_four

Topic: online_algorithms   Node: 915c2465b60d

Provenance: helper lemma. step towards prior_blind_exact_poisson_minimax_and_first_plateau_lattice_splitting

Let x = √k, f = x − ⌊x⌋ and u = min(f, 1−f). For every fixed independence order t with 3 ≤ t ≤ 4, x³ times (1/(2x) minus the shortfall 1 minus the prior-blind uniform contention value) tends to −1/2 + u(1−u)/4 as the capacity k tends to infinity. Equivalently the shortfall is 1/(2√k) + (1/2 − u(1−u)/4)/k^{3/2} + o(k^{−3/2}).
-/

open Filter

/-- Second-order lattice-splitting expansion of the contention shortfall for orders 3 and 4. -/
theorem prior_blind_first_plateau_lattice_splitting_le_four (t : ℕ) (h3 : 3 ≤ t) (h4 : t ≤ 4) :
    Filter.Tendsto (fun k : ℕ =>
      let x := Real.sqrt k
      let f := x - (⌊x⌋₊ : ℝ)
      let u := min f (1 - f)
      x ^ 3 * (1 / (2 * x) - (1 - prior_blind_uniform_contention_value t k))
        - (-(1 / 2) + u * (1 - u) / 4))
      Filter.atTop (nhds (0 : ℝ)) := by
  have z : Tendsto (fun k : ℕ => 1000/Real.sqrt k) atTop (nhds (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    (eventually_atTop.mpr ⟨400,fun k hk => prior_blind_first_plateau_lattice_error_le_four t k h3 h4 hk⟩) z
