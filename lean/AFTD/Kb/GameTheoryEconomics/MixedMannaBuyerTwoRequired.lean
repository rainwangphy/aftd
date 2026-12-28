import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowOfSelectingBuyer
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowStaticPrices
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowOfRemaining
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowSmallResidual
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowSmallItems
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaBuyerZeroRequired

/-!
# mixed_manna_buyer_two_required

Topic: fair_division   Node: fd25b25a7c61

Provenance: helper lemma. OP-13, IN-3183. Three-agent mixed manna price-window route. Compare arXiv:1807.10684. Experiments 86067, 86078, 86084, 86087, 86090.

There is a seven-item square in the residual class of mixed_manna_price_window_remaining with bids (237,210,237) on the moving good and (−210,−204,−204) on the moving chore where exactly buyer 2 works. Here the prices are the maximum of the two nonbuyer bids and every nonbuyer must win its items at that maximum. The allocation must meet the three floors and actual EF1, with all weakly better bundles costing at least as much and strictly better ones strictly more. If the two moving items are together, one may increase the price of the good and decrease that of the chore by the same nonnegative amount before checking bundle demand.
-/

set_option maxRecDepth 12000
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 3600

namespace MannaChoice2
open MannaChoose MannaBuyer MannaWindow
open MannaStatic (bad)
def u : U := ![![237,-210,0,17,-27,-803,-19],![210,-204,12,17,-601,-188,-304],![237,-204,4,16,-35,-92,-38]]
def q : U := ![![237,-204,12,17,-35,-92,-38],![237,-204,4,17,-27,-92,-19],![237,-204,12,17,-27,-188,-19]]
def a : Corners 7 := fun r s => ![if r then 0 else 2,if s then 1 else 2,1,0,0,2,0]
def b : G → Bool := ![true,false,true,true,false,false,false]
def e : Alloc := ![2,1,2,1,2,2,2]
theorem hp : pivots (liftU u) := by
  constructor <;> intro i <;> fin_cases i <;> norm_num [liftU,u,Matrix.cons_val_succ]
theorem hr : residual (liftU u) 0 1 a := by
  apply qualifies u a b
  · unfold premise bad
    decide +kernel
  unfold outside
  decide +kernel
theorem hm : ∀ k, maxima u q k := by
  unfold maxima
  decide +kernel
theorem ok : works (liftU u) 0 1 a 2 := by
  apply yes u q a 2 e (hm _)
  unfold win need
  decide +kernel
theorem fail0 : ¬ works (liftU u) 0 1 a 0 := by
  apply no u q a 0 [{0,1,3,4,6},{0,1,4},{0,1,4,6},{0,1,3,4}] (hm _)
  unfold blocked need bad
  decide +kernel
theorem fail1 : ¬ works (liftU u) 0 1 a 1 := by
  apply no u q a 1 [{2,3},{1,2,3}] (hm _)
  unfold blocked need bad
  decide +kernel
end MannaChoice2

theorem mixed_manna_buyer_two_required :
    ∃ (v : MannaCases.V 7) (A : MannaWindow.Corners 7),
      MannaBuyer.residual v 0 1 A ∧ MannaChoose.pivots v ∧
      ∀ k, MannaBuyer.works v 0 1 A k ↔ k = 2 := by
  refine ⟨_,_,MannaChoice2.hr,MannaChoice2.hp,?_⟩
  intro k
  constructor
  · intro h
    fin_cases k
    · exact (MannaChoice2.fail0 h).elim
    · exact (MannaChoice2.fail1 h).elim
    · rfl
  rintro rfl
  exact MannaChoice2.ok
