import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraphOneVacancyTwoLayerReduction
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting

/-!
# supertoken_cycle_rooted_one_switch_property

Topic: graphs   Node: 8f757dfce7c2

Provenance: helper lemma. One-switch route for the rooted double-layer bottleneck of arXiv:2611.06275 Conjecture 4.5; experiments 47802, 47888, 48671 and 48681.

For a given m, the bounded one-switch property says that for every root and every pair of uniform two-label-per-site endpoint configurations on the (2m+1)-cycle, there is a rooted walk of length at most 2(2m+1)m together with two labels and a cut time, such that the first label stays at the root through the cut and the second stays at the root from the cut to the end.
-/

def supertoken_cycle_rooted_one_switch_property (m : ℕ) : Prop :=
  ∀ (r : Fin (2*m+1))
    (X Y : SupertokenRooted.region ((2*m+1)*2) r),
    SupertokenRooted.uniform X.val → SupertokenRooted.uniform Y.val →
    ∃ p : ((supertoken_graph (SimpleGraph.cycleGraph (2*m+1)) ((2*m+1)*2) 3).induce
      (SupertokenRooted.region ((2*m+1)*2) r)).Walk X Y,
      p.length ≤ ((2*m+1)*2)*m ∧
      ∃ (i j : Fin ((2*m+1)*2)) (cut : ℕ), cut ≤ p.length ∧
        (∀ t, t ≤ cut → (p.getVert t).val.val i = r) ∧
        (∀ t, cut ≤ t → t ≤ p.length → (p.getVert t).val.val j = r)
