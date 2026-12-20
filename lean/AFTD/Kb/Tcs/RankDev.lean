import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# rank_dev

Topic: graphs   Node: 288bc099f4d9

Provenance: helper lemma. step towards spearman_positivity_trees_and_unicyclic

The rank deviation of a function g on a finite type at v is the number of elements strictly below g v minus the number strictly above g v.
-/

/-- Rank deviation: #{u | g u < g v} - #{u | g v < g u}. -/
noncomputable def rank_dev {V : Type*} [Fintype V] [DecidableEq V] {α : Type*} [LinearOrder α]
    (g : V → α) (v : V) : ℝ := ((Finset.univ.filter (fun u => g u < g v)).card : ℝ) -
    ((Finset.univ.filter (fun u => g v < g u)).card : ℝ)
