import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol

/-!
# cake_cuts_from

Topic: fair_division   Node: 6f20f6fb73ce

Provenance: helper lemma. OP-4191, IN-2663, session 6. Experiment 76228. Compare cake_four_fixed_quantiles_obstruction for a restriction on final endpoints. Related query bounds https://hexagonmath.org/pdf/2612.00180v2. This restriction fixes possible cuts for two recipients before the valuations are known.

A four-agent query tree obeys menu M when, at every Cut node addressed to agents 2 or 3, the pair of the starting point and target is in the finite set M. Check all subtrees, including the branch for a missing answer. Evaluations and cuts to agents 0 and 1 are unrestricted.
-/

def cake_cuts_from (M : Finset (ℝ × ℝ)) : RwCakeProtocol 4 → Prop
  | .leaf _ _ _ => True
  | .eval _ _ _ q => ∀ y, cake_cuts_from M (q y)
  | .cut i x a q => (i.val < 2 ∨ (x,a) ∈ M) ∧ ∀ y, cake_cuts_from M (q y)
