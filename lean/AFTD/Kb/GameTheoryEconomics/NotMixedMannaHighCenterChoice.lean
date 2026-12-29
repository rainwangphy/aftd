import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaForcedClonePairs
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfClonePrices
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaOwnerOrderTransfer
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape

/-!
# not_mixed_manna_high_center_choice

Topic: fair_division   Node: 620563eae1dd

Provenance: original. Related work: IN-3334, OP-13, arXiv:1807.10684. Obstruction to the residual price rule z>y in the search for mixed_manna_clone_choice. Experiments 91016, 91049, 91065 and 91074. Use the certificates in mixed_manna_forced_clone_pairs.

Use three additive real rows v on m items with weakly common signs and no allocation giving all three agents nonnegative utility. A square consists of two distinct items g,c with v₂(g)>0 and v₂(c)<0 and four complete allocations indexed by bits a,b. Each allocation gives each item to a maximizing row. Item g goes to 0 if a=1 and 2 otherwise. Item c goes to 1 if b=1 and 2 otherwise. Each other item has a constant recipient. An arrow denotes strict envy persisting after any single deletion on either side. Require an arrow 0→1 in 00, one toward 2 in 01 and one from 2 in 10. In addition, require one of the following. There is 1→0 in 11, or both 1→2 in 11 and 2→0 in 10, or both 2→0 in 11 and 1→2 in 01. A choice k succeeds if replacing the two rows other than k by their itemwise maximum permits a complete allocation that is EF1 and Pareto efficient for the resulting profile and assigns each item to a recipient whose entry for that item was unchanged. EF1 permits deleting at most one item in total from the two bundles in each comparison. Efficiency is among integral assignments. The following universal assertion is false. For every natural m, every real valuation matrix v indexed by Fin 3 and Fin m, all pivot items g and c in Fin m and any family A of type MannaWindow.Corners m, if the square condition MannaDuo.square v g c A holds, and if agent 1's value of its own bundle at A false false is strictly less than agent 2's value of its own bundle at A true true, then MannaDuo.works v 0 holds. Here MixedManna.value v B i j denotes i's value of j's bundle at B. Thus the test compares agent 1 with bundle 1 at 00 to agent 2 with bundle 2 at 11. The negation is outside all the quantifiers.
-/

namespace MannaHighCenter
open MannaDuo MannaDuoCheck MannaBoundary MannaSplit MannaWindow MixedManna Finset
set_option maxHeartbeats 7500000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 4500
abbrev Item := Fin 7
abbrev Plan := Item → I
def row : I → Item → ℤ := ![
  ![110,-105,-3,-3,-7,-7,0],
  ![109,-100,-11,-11,-11,-11,0],
  ![110,-100,-10,-10,-10,-10,1]]
def corners : Corners 7 := fun a b =>
  ![if a then 0 else 2,if b then 1 else 2,0,0,0,0,2]
theorem leading : ∀ a b t i, row i t ≤ row (corners a b t) t := by decide +kernel
theorem noNN (B : Plan) (h : ∀ i, 0 ≤ w row B i) : False := by
  have s : ∑ i, w row B i = ∑ x, row (B x) x := by
    unfold MannaDuoCheck.w MannaDuoCheck.pay
    simp only [allocation_bundle,sum_filter]
    rw [sum_comm]
    simp
  have tot : ∑ x, row (corners false false x) x < 0 := by decide +kernel
  have z : 0 ≤ ∑ x, row (B x) x := by
    rw [← s]
    exact sum_nonneg fun i _ => h i
  exact tot.not_ge (z.trans (sum_le_sum fun x _ => leading false false x (B x)))

theorem actual7 : square (MannaDuoCheck.cast row) 0 1 corners := by
  have same : ∀ i t, if (![true,false,false,false,false,false,true] :
      Item → Bool) t then 0 ≤ row i t else row i t ≤ 0 := by decide +kernel
  have f : bad row (corners false false) 0 1 ∧ bad row (corners false true) 1 2 ∧
      bad row (corners true false) 2 0 ∧ bad row (corners true true) 1 0 := by
    unfold bad; decide +kernel
  refine ⟨⟨![true,false,false,false,false,false,true],
    fun i t => by simpa [MannaDuoCheck.cast] using same i t⟩,?_,
    ⟨by decide,fun _ _ => rfl,fun _ _ => rfl,?_,?_⟩,
    by change (0 : ℝ) < ((110 : ℤ) : ℝ); norm_num,
    by change ((-100 : ℤ) : ℝ) < 0; norm_num,?_⟩
  · rintro ⟨B,h⟩
    exact noNN B fun i => by simpa [own,cv,w] using h i
  · intro a b t g c
    fin_cases t <;> first | rfl | exact (g rfl).elim | exact (c rfl).elim
  · intro a b t i
    simpa [MannaDuoCheck.cast] using leading a b t i
  exact ⟨(bv _ _ _ _).mpr f.1,Or.inr ((bv _ _ _ _).mpr f.2.1),
    Or.inl ((bv _ _ _ _).mpr f.2.2.1),Or.inl ((bv _ _ _ _).mpr f.2.2.2)⟩

def others : List Plan :=
  [![2,2,0,0,2,2,2],![2,2,0,0,2,0,2],![0,0,2,0,2,2,2],![0,0,0,0,2,2,2]]
theorem stop : ¬ works (MannaDuoCheck.cast row) 0 := by
  have chk : ∀ a b c d e f g : I, MannaDuoCheck.loss row 0 ![a,b,c,d,e,f,g] others := by
    unfold MannaDuoCheck.loss fits dom bad
    decide +kernel
  rintro ⟨B,h,f,p⟩
  refine impossible (L := others) ?_ h f p
  have e : B = ![B 0,B 1,B 2,B 3,B 4,B 5,B 6] := by funext t; fin_cases t <;> rfl
  rw [e]
  exact chk _ _ _ _ _ _ _
end MannaHighCenter

open MannaHighCenter MixedManna

theorem not_mixed_manna_high_center_choice : ¬ (∀ (m : ℕ)
    (v : Fin 3 → Fin m → ℝ) (g c : Fin m) (A : MannaWindow.Corners m),
    MannaDuo.square v g c A →
    value v (A false false) 1 1 < value v (A true true) 2 2 →
    MannaDuo.works v 0) := by
  intro h
  apply stop
  apply h 7 _ _ _ _ actual7
  rw [MannaDuoCheck.cv,MannaDuoCheck.cv]
  have p : MannaDuoCheck.pay row (corners false false) 1 1 <
      MannaDuoCheck.pay row (corners true true) 2 2 := by decide +kernel
  exact_mod_cast p
