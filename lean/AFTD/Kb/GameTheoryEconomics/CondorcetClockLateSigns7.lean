import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockResidueSign

/-!
# condorcet_clock_late_signs_7

Topic: social_choice   Node: 40a6503d1b7c

Provenance: helper lemma. Serves OP-4157 (IN-2762). See state/campaigns/condorcet_four_tools/clock_five.md, experiment 78024.

Computed certificate for price list number 7 of the clock rule at late observation times (time parameter q in [.12,.24), common survival between .58 and .58+.42q, branch without the retention term). The three Boolean checks evaluate to true: the cleared ordered retirement inequality at the lower end and at the upper end of the common survival interval, for all ten positions of the common time and numbers of live private atoms, and the cleared terminal budget at all 35 sorted triples of moment vectors, both ends of the readiness interval and four intervals of the fast mass. Each check says that a polynomial in nonnegative variables has only nonnegative coefficients.
-/

theorem condorcet_clock_late_signs_7 : LateSign.ordOK 7 false = true ∧ LateSign.ordOK 7 true = true ∧ LateSign.termOK 7 = true := by
  set_option maxRecDepth 100000 in
  refine ⟨?_,?_,?_⟩ <;> decide +kernel
