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
# mixed_manna_buyer_one_required

Topic: fair_division   Node: a379b7a27573

Provenance: helper lemma. OP-13, IN-3183. Three-agent mixed manna price-window route. Compare arXiv:1807.10684. Experiments 86067, 86078, 86084, 86087, 86090.

There is a seven-item square in the residual class of mixed_manna_price_window_remaining with bids (237,210,237) on the moving good and (−210,−204,−204) on the moving chore where exactly buyer 1 works. Here the prices are the maximum of the two nonbuyer bids and every nonbuyer must win its items at that maximum. The allocation must meet the three floors and actual EF1, with all weakly better bundles costing at least as much and strictly better ones strictly more. If the two moving items are together, one may increase the price of the good and decrease that of the chore by the same nonnegative amount before checking bundle demand.
-/

set_option maxRecDepth 12000
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 3600

namespace MannaChoice1
open MannaChoose MannaBuyer MannaWindow
open MannaStatic (bad)
def u : U := ![![237,-210,0,17,-25,-469,-23],![210,-204,2,6,-41,-77,-143],![237,-204,1,1,-33,-1,-36]]
def q : U := ![![237,-204,2,6,-33,-1,-36],![237,-204,1,17,-25,-1,-23],![237,-204,2,17,-25,-77,-23]]
def a : Corners 7 := fun r s => ![if r then 0 else 2,if s then 1 else 2,1,0,0,2,0]
def b : G → Bool := ![true,false,true,true,false,false,false]
def e : Alloc := ![2,2,2,1,1,2,0]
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
theorem ok : works (liftU u) 0 1 a 1 := by
  apply yes u q a 1 e (hm _)
  unfold win need
  decide +kernel
theorem fail0 : ¬ works (liftU u) 0 1 a 0 := by
  apply no u q a 0 [{0,1,3,4,6},{0,1,4},{6},{0,1,3,4}] (hm _)
  unfold blocked need bad
  decide +kernel
theorem fail2 : ¬ works (liftU u) 0 1 a 2 := by
  apply no u q a 2 [{2,5},{0,1,2,3,5},{4,5},{0,4,5},{2,3,5},{0,2,4,5,6}] (hm _)
  unfold blocked need bad
  decide +kernel
end MannaChoice1

theorem mixed_manna_buyer_one_required :
    ∃ (v : MannaCases.V 7) (A : MannaWindow.Corners 7),
      MannaBuyer.residual v 0 1 A ∧ MannaChoose.pivots v ∧
      ∀ k, MannaBuyer.works v 0 1 A k ↔ k = 1 := by
  refine ⟨_,_,MannaChoice1.hr,MannaChoice1.hp,?_⟩
  intro k
  constructor
  · intro h
    fin_cases k
    · exact (MannaChoice1.fail0 h).elim
    · rfl
    · exact (MannaChoice1.fail2 h).elim
  rintro rfl
  exact MannaChoice1.ok
