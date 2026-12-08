import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanHigherStaticShortageProperty
import AFTD.Kb.Tcs.RecamanHigherDirectRepairFalse
import AFTD.Kb.Tcs.RecamanStaticShortageImpliesHigherDirect

/-!
# recaman_higher_static_shortage_false

Topic: combinatorics   Node: 598a709722a5

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §7; matching route for witnessed up-steps.

Some blocked backward-closed matching of witnessed up-steps has no later higher owner with a static shortage of eligible descents among its possible other owners.
-/

theorem recaman_higher_static_shortage_false : ¬ recaman_higher_static_shortage_property := by
  intro h
  exact recaman_higher_direct_repair_false (recaman_static_shortage_implies_higher_direct h)
