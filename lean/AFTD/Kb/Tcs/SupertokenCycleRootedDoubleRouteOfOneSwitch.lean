import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenCycleRootedOneSwitchProperty
import AFTD.Kb.Tcs.SupertokenGraphOneVacancyTwoLayerReduction
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting

/-!
# supertoken_cycle_rooted_double_route_of_one_switch

Topic: graphs   Node: e5f82df7b67d

Provenance: helper lemma. One-switch route for the rooted double-layer bottleneck of arXiv:2611.06275 Conjecture 4.5; experiments 47802, 47888, 48671 and 48681.

For any m, the one-switch property implies the rooted double-layer route bound on the odd cycle.
-/

theorem supertoken_cycle_rooted_double_route_of_one_switch (m : ℕ)
    (h : supertoken_cycle_rooted_one_switch_property m) :
    SupertokenRooted.doubleRoute (SimpleGraph.cycleGraph (2*m+1)) m := by
  intro r X Y hx hy
  obtain ⟨p,hp,_⟩ := h r X Y hx hy
  exact ⟨p,hp⟩
