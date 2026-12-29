import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaForcedClonePairs
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfClonePrices
import AFTD.Kb.GameTheoryEconomics.MixedMannaOwnerOrderTransfer
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceAlternative
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaSupportedIsEfficient
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaTwoOrderings
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# not_mixed_manna_pivot_choice

Topic: fair_division   Node: c06665bd6bfd

Provenance: original. Related work: IN-3334, OP-13, arXiv:1807.10684. Combine mixed_manna_price_alternative with the comparison test in mixed_manna_owner_order_transfer. The row left unchanged is chosen at the price scale supplied by the square. Refutes an intermediate proposed rule only. Use the grouped search and dominance witnesses in 90844, 90855, 90863, 90865 and 90974.

Use three additive real rows v on m items with weakly common signs and no allocation giving all three agents nonnegative utility. A square consists of two distinct items g,c with v₂(g)>0 and v₂(c)<0 and four complete allocations indexed by bits a,b. Each allocation gives each item to a maximizing row. Item g goes to 0 if a=1 and 2 otherwise. Item c goes to 1 if b=1 and 2 otherwise. Each other item has a constant recipient. An arrow denotes strict envy persisting after any single deletion on either side. Require an arrow 0→1 in 00, one toward 2 in 01 and one from 2 in 10. In addition, require one of the following. There is 1→0 in 11, or both 1→2 in 11 and 2→0 in 10, or both 2→0 in 11 and 1→2 in 01. A choice k succeeds if replacing the two rows other than k by their itemwise maximum permits a complete allocation that is EF1 and Pareto efficient for the resulting profile and assigns each item to a recipient whose entry for that item was unchanged. EF1 permits deleting at most one item in total from the two bundles in each comparison. Efficiency is among integral assignments. The following universal claim is false. For every natural number m, every such profile and every such square, the choice k=0 succeeds if v₂(g)+v₂(c)≤0, and the choice k=1 succeeds otherwise. This is the pivot-sum choice rule MannaDuo.rule, required uniformly over the number of items.
-/

namespace MannaPivotFailure
open MannaDuo MannaDuoCheck MannaBoundary MannaSplit MannaWindow MixedManna Finset
set_option maxHeartbeats 7500000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 4500
abbrev Item := Fin 10
abbrev Plan := Item → I
def row : I → Item → ℤ := ![
  ![79,-68,18,-14,-14,-103,2,2,2,2],
  ![78,-61,14,-23,-23,-53,1,1,1,1],
  ![79,-61,19,-21,-21,-53,13,13,13,13]]
def corners : Corners 10 := fun a b =>
  ![if a then 0 else 2,if b then 1 else 2,2,0,0,2,2,2,2,2]
def gap (x : Item) (i : I) : ℤ := row (corners false false x) x - row i x
theorem leading : ∀ a b t i, row i t ≤ row (corners a b t) t := by decide +kernel
theorem reach (B : Plan) (h : ∀ i, 0 ≤ w row B i) : ∀ t, gap t (B t) ≤ 8 := by
  have s : ∑ i, w row B i = ∑ x, row (B x) x := by
    unfold MannaDuoCheck.w MannaDuoCheck.pay
    simp only [allocation_bundle,sum_filter]
    rw [sum_comm]
    simp
  have tot : ∑ x, row (corners false false x) x = 8 := by decide +kernel
  have z : 0 ≤ ∑ x, row (B x) x := by
    rw [← s]
    exact sum_nonneg fun i _ => h i
  intro t
  apply le_trans (single_le_sum (f := fun x => gap x (B x))
    (fun x _ => sub_nonneg.mpr (leading false false x (B x))) (mem_univ t))
  unfold gap
  rw [sum_sub_distrib,tot]
  exact sub_le_self _ z

theorem unpack10 (B : Plan) :
    B = ![B 0,B 1,B 2,B 3,B 4,B 5,B 6,B 7,B 8,B 9] := by
  funext t; fin_cases t <;> rfl
theorem noNN (B : Plan) : ¬ ∀ i, 0 ≤ w row B i := by
  have chk : ∀ a : I, gap 0 a ≤ 8 → ∀ b : I, gap 1 b ≤ 8 →
      ∀ c : I, gap 2 c ≤ 8 → ∀ d : I, gap 3 d ≤ 8 →
      ∀ e : I, gap 4 e ≤ 8 → ∀ f : I, gap 5 f ≤ 8 →
      ∀ g : I, gap 6 g ≤ 8 → ∀ l : I, gap 7 l ≤ 8 →
      ∀ r : I, gap 8 r ≤ 8 → ∀ s : I, gap 9 s ≤ 8 →
        ¬ ∀ i, 0 ≤ w row ![a,b,c,d,e,f,g,l,r,s] i := by
    decide +kernel
  intro h
  have ht := reach B h
  rw [unpack10 B] at h
  exact chk _ (ht 0) _ (ht 1) _ (ht 2) _ (ht 3) _ (ht 4) _ (ht 5) _
    (ht 6) _ (ht 7) _ (ht 8) _ (ht 9) h

theorem actual10 : square (MannaDuoCheck.cast row) 0 1 corners := by
  have same : ∀ i t, if (![true,false,true,false,false,false,true,true,true,true] :
      Item → Bool) t then 0 ≤ row i t else row i t ≤ 0 := by decide +kernel
  have f : bad row (corners false false) 0 1 ∧ bad row (corners false true) 1 2 ∧
      bad row (corners true false) 2 0 ∧ bad row (corners true true) 1 0 := by
    unfold bad; decide +kernel
  refine ⟨⟨![true,false,true,false,false,false,true,true,true,true],
    fun i t => by simpa [MannaDuoCheck.cast] using same i t⟩,?_,
    ⟨by decide,fun _ _ => rfl,fun _ _ => rfl,?_,?_⟩,
    by change (0 : ℝ) < ((79 : ℤ) : ℝ); norm_num,
    by change ((-61 : ℤ) : ℝ) < 0; norm_num,?_⟩
  · rintro ⟨B,h⟩
    exact noNN B fun i => by simpa [own,cv,w] using h i
  · intro a b t g c
    fin_cases t <;> first | rfl | exact (g rfl).elim | exact (c rfl).elim
  · intro a b t i
    simpa [MannaDuoCheck.cast] using leading a b t i
  exact ⟨(bv _ _ _ _).mpr f.1,Or.inr ((bv _ _ _ _).mpr f.2.1),
    Or.inl ((bv _ _ _ _).mpr f.2.2.1),Or.inl ((bv _ _ _ _).mpr f.2.2.2)⟩

def mayTake (x : Item) (a : I) := copyAt row 1 a x = row a x
def rivals : List Plan :=
  [![0,0,2,0,0,2,0,2,2,2],![1,1,0,0,0,0,0,0,0,0],
   ![1,1,1,0,2,1,2,2,2,2],![1,1,2,2,2,1,0,0,0,0],
   ![0,0,2,0,0,0,0,0,0,0],![0,0,2,0,1,0,0,0,0,0],
   ![1,0,1,0,2,1,0,0,0,0],![1,1,1,2,2,1,1,2,2,2]]
def ruled (B : Plan) :=
  (∃ i j, bad (copyAt row 1) B i j) ∨ ∃ C ∈ rivals, dom (copyAt row 1) C B
def table (a : I) :=
  ∀ b : I, mayTake 1 b → ∀ c : I, mayTake 2 c → ∀ d : I, mayTake 3 d →
  ∀ e : I, mayTake 4 e → ∀ f : I, mayTake 5 f → ∀ g : I, mayTake 6 g →
  ∀ l : I, mayTake 7 l → ∀ r : I, mayTake 8 r → ∀ s : I, mayTake 9 s →
    ruled ![a,b,c,d,e,f,g,l,r,s]
theorem table0 : table 0 := by
  unfold table mayTake ruled dom bad
  decide +kernel
theorem table1 : table 1 := by
  unfold table mayTake ruled dom bad
  decide +kernel
theorem table2 : table 2 := by
  unfold table mayTake ruled dom bad
  decide +kernel
theorem stop : ¬ works (MannaDuoCheck.cast row) 1 := by
  rintro ⟨B,h,f,p⟩
  have a : ∀ t, mayTake t (B t) := (fit _ _ _).mp h
  have t : ∀ i, table i := by
    intro i
    fin_cases i
    · exact table0
    · exact table1
    exact table2
  refine impossible (L := rivals) (Or.inr ?_) h f p
  rw [unpack10 B]
  exact t (B 0) _ (a 1) _ (a 2) _ (a 3) _ (a 4) _ (a 5) _ (a 6) _ (a 7) _ (a 8) _ (a 9)
end MannaPivotFailure

open MannaPivotFailure

theorem not_mixed_manna_pivot_choice : ¬ (∀ m : ℕ, MannaDuo.rule m) := by
  intro h
  have z : ¬ MannaDuoCheck.cast row 2 0 + MannaDuoCheck.cast row 2 1 ≤ 0 := by
    change ¬ ((79 : ℤ) : ℝ) + ((-61 : ℤ) : ℝ) ≤ 0
    norm_num
  have s := h 10 _ _ _ _ actual10
  rw [if_neg z] at s
  exact stop s
