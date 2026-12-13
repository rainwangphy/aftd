import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindPoissonLosses
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue
import AFTD.Kb.Tcs.PriorBlindContentionFinitePoissonCertificate
import AFTD.Kb.Tcs.PriorBlindContentionFirstFourOrderPlateau
import AFTD.Kb.Tcs.PriorBlindPoissonMomentLaw
import AFTD.Kb.Tcs.PoissonTaylorWeight
import AFTD.Kb.Tcs.PriorBlindPoissonLossesUpperBound
import AFTD.Kb.Tcs.PoissonTaylorWeightEqPartialExp
import AFTD.Kb.Tcs.PoissonTaylorWeightMoment
import AFTD.Kb.Tcs.PriorBlindPoissonLossesNonempty
import AFTD.Kb.Tcs.PriorBlindPoissonLossesValueLeSSup
import AFTD.Kb.Tcs.PriorBlindFirstPlateauLatticeSplittingLeFour
import AFTD.Kb.Tcs.PriorBlindFirstPlateauLatticeSplittingFiveOrSix
import AFTD.Kb.Tcs.PriorBlindExactPoissonMinimax

/-!
# prior_blind_exact_poisson_minimax_and_first_plateau_lattice_splitting

Topic: online_algorithms   Node: 46d1ff065af4

Provenance: original. Related work: OP-3532, proposed here following OP-3053, arXiv:2612.01408 and arXiv:2406.15876. The known one-sided finite moment certificate and first-order plateau do not assert this equality or expansion.

The following two assertions hold. For all natural numbers t ≥ 2 and k ≥ 1, the least upper bound of prior_blind_poisson_losses t k is 1 minus prior_blind_uniform_contention_value t k. For every fixed natural number t from 3 to 6 inclusive, as the natural number k tends to infinity, put x = √k, f = x minus its natural floor, u = min(f,1−f), w = u(1−u)/4. Write A = −1/2+w when t ≤ 4, A = 11/8+w when t = 6, and for t = 5 use A = 19/32−u²/4 when u ≤ 1/4 and A = 5/8−w otherwise. Then x³ times (1/(2x) minus (1 minus prior_blind_uniform_contention_value t k)), minus A, tends to zero.
-/

open Filter in
open scoped Topology in
theorem prior_blind_exact_poisson_minimax_and_first_plateau_lattice_splitting :
    (∀ t k : ℕ, 2 ≤ t → 1 ≤ k →
      IsLUB (prior_blind_poisson_losses t k) (1 - prior_blind_uniform_contention_value t k)) ∧
    (∀ t : ℕ, 3 ≤ t → t ≤ 6 →
      Tendsto (fun k : ℕ =>
        let x := Real.sqrt k
        let f := x - (⌊x⌋₊ : ℝ)
        let u := min f (1-f)
        let w := u*(1-u)/4
        let A : ℝ := if t ≤ 4 then -(1/2)+w
          else if t = 6 then 11/8+w
          else if u ≤ 1/4 then 19/32-u^2/4 else 5/8-w
        x^3 * (1/(2*x) - (1-prior_blind_uniform_contention_value t k)) - A)
        atTop (𝓝 0)) := by
  refine ⟨prior_blind_exact_poisson_minimax,?_⟩
  intro t h3 h6
  by_cases h : t ≤ 4
  · simpa only [if_pos h] using prior_blind_first_plateau_lattice_splitting_le_four t h3 h
  · simpa only [if_neg h] using prior_blind_first_plateau_lattice_splitting_five_or_six t (by omega) h6
