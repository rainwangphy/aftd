import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceAlternative
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceRegular
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceColoring
import AFTD.Kb.GameTheoryEconomics.MixedMannaSupportedIsEfficient
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceSquare
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# ef1_po_mixed_manna_three_of_price_window

Topic: fair_division   Node: 7da31ff03ff8

Provenance: original. Related work: OP-13, arXiv:1807.10684. Reduces existence to the price window after the obstruction to the cyclic approach in not_mixed_manna_cyclic_escape.

Fix m. Assume the following implication holds for every table u of real additive values for three agents on m items, every choice of two items g,c and every family A of four complete assignments indexed by two bits. Suppose every item has three nonnegative values or three nonpositive values. The four specified allocations indexed by bits a,b give every item to a maximizing agent. The two specified items g,c are distinct and go respectively to 0 when a=1 and 1 when b=1, otherwise to 2. All remaining items have the same owner throughout. Agent 2 values g positively and c negatively. An arrow denotes strict envy persisting under deletion of any one item in either bundle. In 00 there is an arrow from 0 to 1, in 01 one toward 2, and in 10 one from 2. In addition, 11 has an arrow from 1 to 0, or 11 has 1 to 2 and 10 has 2 to 0, or 11 has 2 to 0 and 01 has 1 to 2. These conditions imply that there exists a complete EF1 and Pareto-optimal assignment B with own utilities at least the own utility of agent 0 in A(00), of agent 1 in A(11) and of agent 2 in A(10), respectively. Assuming that implication for m, conclude that for every table of arbitrary real additive values for three agents on m items there exists a complete EF1 Pareto-optimal allocation.
-/

set_option maxHeartbeats 2400000
namespace MannaMesh
open MixedManna
variable {m : ℕ}
theorem conclude (v : Table m) (hs : MannaCycle.same v) (st : step m) :
    ∃ A, fair v A ∧ efficient v A := by
  rcases mixed_manna_price_alternative m v with ⟨A,h,f⟩|⟨w,e,g,c,A,hw,cell,hg,hc,pat⟩
  · exact ⟨A,h,weightsEff _ _ f⟩
  by_contra hn
  obtain ⟨B,hf,hp,_⟩ := st _ _ _ _ (pull_same v w e hw hs) cell hg hc pat
  exact pull_elusive v w e hw hn ⟨B,hf,hp⟩
end MannaMesh

theorem ef1_po_mixed_manna_three_of_price_window (m : ℕ)
    (st : ∀ (u : Fin 3 → Fin m → ℝ) (g c : Fin m) (A : MannaWindow.Corners m),
      MannaCycle.same u → MannaWindow.cell u g c A → 0 < u 2 g → u 2 c < 0 →
      MannaWindow.pattern u A → MannaWindow.rescue u A)
    (v : Fin 3 → Fin m → ℝ) :
    ∃ A, MixedManna.fair v A ∧ MixedManna.efficient v A := by
  obtain ⟨A,h,p⟩ := MannaMesh.conclude (MannaUnify.clip v) (MannaUnify.clip_sign v) st
  exact ⟨A,MannaUnify.lower v A h p⟩
