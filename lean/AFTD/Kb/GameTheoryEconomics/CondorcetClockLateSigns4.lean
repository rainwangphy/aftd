import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockResidueSign

/-!
# condorcet_clock_late_signs_4

Topic: social_choice   Node: 7896c1cf51c4

Provenance: helper lemma. Serves OP-4157 (IN-2762). See state/campaigns/condorcet_four_tools/clock_five.md, experiment 78024.

Computed certificate for price list number 4 of the clock rule at late observation times (time parameter q in [.12,.20000008), common survival between .58 and .58+.42q, branch with the retention term). The three Boolean checks evaluate to true: the cleared ordered retirement inequality at the lower end and at the upper end of the common survival interval, for all ten positions of the common time and numbers of live private atoms, and the cleared terminal budget at all 35 sorted triples of moment vectors, both ends of the readiness interval and four intervals of the fast mass. Each check says that a polynomial in nonnegative variables has only nonnegative coefficients.
-/

theorem condorcet_clock_late_signs_4 : LateSign.ordOK 4 false = true ∧ LateSign.ordOK 4 true = true ∧ LateSign.termOK 4 = true := by
  set_option maxRecDepth 100000 in
  refine ⟨?_,?_,?_⟩ <;> decide +kernel
