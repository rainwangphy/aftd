import AFTD.Prelude
import AFTD.Kb.Tcs.JeffreysRenyiSdpi
import AFTD.Kb.Tcs.QarySymmetricCriticalOrder
import AFTD.Kb.Tcs.QarySymmetricJeffreysRenyiSdpiSubOne
import AFTD.Kb.Tcs.QarySymmetricJeffreysRenyiSdpiBetweenOneAndCritical
import AFTD.Kb.Tcs.QarySymmetricJeffreysRenyiSdpiLeCriticalOfEq

/-!
# op_3413_qary_symmetric_jeffreys_renyi_critical_order

Topic: information   Node: b2e593cfe095

Provenance: formalization of a published result. Source: arXiv:2612.13851 Conjecture 1

For every natural number q ≥ 3, real transition probabilities v > 0 and u > 0 with u ≠ v and v + (q - 1 : ℝ) * u = 1, and order ρ > 0 with ρ ≠ 1, the Jeffreys-Rényi SDPI coefficient jeffreys_renyi_sdpi q v u ρ equals (v - u)^2 / (v + u) if and only if ρ ≤ qary_symmetric_critical_order q v u.
-/

/-- Conjecture 1: For a q-ary symmetric channel with q ≥ 3, the Jeffreys-Rényi SDPI coefficient equals (v - u)² / (v + u) if and only if ρ ≤ ρ_c(W). -/
theorem op_3413_qary_symmetric_jeffreys_renyi_critical_order
    (q : ℕ) (hq : 3 ≤ q) (v u : ℝ) (hv : 0 < v) (hu : 0 < u) (hne : u ≠ v)
    (hsum : v + (q - 1 : ℝ) * u = 1) (ρ : ℝ) (hρ_pos : 0 < ρ) (hρ_ne : ρ ≠ 1) :
    jeffreys_renyi_sdpi q v u ρ = (v - u) ^ 2 / (v + u) ↔ ρ ≤ qary_symmetric_critical_order q v u := by
  refine ⟨qary_symmetric_jeffreys_renyi_sdpi_le_critical_of_eq q hq v u hv hu hne hsum ρ hρ_pos hρ_ne,?_⟩
  intro h
  rcases lt_or_gt_of_ne hρ_ne with lo|hi
  · exact qary_symmetric_jeffreys_renyi_sdpi_sub_one q hq v u hv hu hne hsum ρ hρ_pos lo
  exact qary_symmetric_jeffreys_renyi_sdpi_between_one_and_critical q hq v u hv hu hne hsum ρ hi h
