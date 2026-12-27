import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceSquare
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary

/-!
# mixed_manna_split_pivots_floor_obstruction

Topic: fair_division   Node: 46a1e7251bb4

Provenance: helper lemma. OP-13, arXiv:1807.10684. Obstruction to using simultaneous equal splitting of the two moving items to rescue the original floors in mixed_manna_price_window.

Three agents with identical item values (3,−100,1,1) have a price square on the first two items with the remaining items at agent 1. It has weakly common signs, maximizing ownership, positive first and negative second pivot, and the required failure pattern. For every n at least three, replace each pivot by n equal items, leaving the two unit goods unchanged. No EF1 allocation in the split instance keeps agent 0 at its original utility in corner 00.
-/

set_option maxHeartbeats 1600000
namespace MannaPivotPieces
open Finset MixedManna MannaWindow
variable {M : Type} [Fintype M] [DecidableEq M]

theorem bound (w : M → ℝ) (B : M → Fin 3)
    (size : ∀ t, -(100/3 : ℝ) ≤ w t ∧ w t ≤ 100/3)
    (h : fair (fun _ => w) B) (i : Fin 3) :
    value (fun _ => w) B 0 0 - 100/3 ≤ value (fun _ => w) B i i := by
  have eq : value (fun _ => w) B i 0 = value (fun _ => w) B 0 0 := rfl
  rcases h i 0 with e|⟨t,_,l⟩
  · linarith
  rw [erase_value (fun _ => w) B i 0 t,erase_value (fun _ => w) B i i t,eq] at l
  obtain ⟨lo,hi⟩ := size t
  by_cases hh : i = 0
  · subst i; linarith
  by_cases h0 : B t = 0
  · rw [if_pos h0,if_neg (show B t ≠ i by rw [h0]; exact Ne.symm hh)] at l
    linarith
  rw [if_neg h0] at l
  split at l <;> linarith

theorem total (w : M → ℝ) (B : M → Fin 3)
    (size : ∀ t, -(100/3 : ℝ) ≤ w t ∧ w t ≤ 100/3)
    (h : fair (fun _ => w) B) (h0 : 0 ≤ value (fun _ => w) B 0 0) :
    -(200/3 : ℝ) ≤ ∑ t, w t := by
  have eq : ∑ i, value (fun _ => w) B i i = ∑ t, w t := by
    simp only [value,allocation_bundle,sum_filter]
    rw [sum_comm]
    simp
  rw [← eq,Fin.sum_univ_three]
  linarith only [h0,bound w B size h 1,bound w B size h 2]

end MannaPivotPieces
open Finset MixedManna MannaWindow MannaPivotPieces

theorem mixed_manna_split_pivots_floor_obstruction :
    let v : Fin 3 → Fin 4 → ℝ := fun _ => ![3,-100,1,1]
    let A : MannaWindow.Corners 4 := fun a b => ![if a then 0 else 2,if b then 1 else 2,1,1]
    MannaCycle.same v ∧ MannaWindow.cell v 0 1 A ∧ 0 < v 2 0 ∧ v 2 1 < 0 ∧
      MannaWindow.pattern v A ∧
    ∀ n : ℕ, 3 ≤ n →
      let w : Fin n ⊕ Fin n ⊕ Fin 2 → ℝ :=
        Sum.elim (fun _ => 3 / (n : ℝ)) (Sum.elim (fun _ => -100 / (n : ℝ)) (fun _ => 1))
      ¬ ∃ B : Fin n ⊕ Fin n ⊕ Fin 2 → Fin 3, MixedManna.fair (fun _ => w) B ∧
        MixedManna.value v (A false false) 0 0 ≤ MixedManna.value (fun _ => w) B 0 0 := by
  intro v A
  have hn20 : (2 : Fin 3) ≠ 0 := by decide
  have hn21 : (2 : Fin 3) ≠ 1 := by decide
  refine ⟨?_,?_,by norm_num [v],by norm_num [v],?_,?_⟩
  · refine ⟨![true,false,true,true],?_⟩
    intro i x
    fin_cases x <;> norm_num [v]
  · refine ⟨by decide,by decide,by decide,by decide,?_⟩
    exact fun _ _ _ _ => le_rfl
  · refine ⟨?_,Or.inr ?_,Or.inl ?_,Or.inl ?_⟩
    all_goals
      constructor
      · norm_num [value,allocation_bundle,sum_filter,Fin.sum_univ_succ,v,A,hn20,hn21,hn20.symm,hn21.symm]
      · intro t _
        rw [erase_value,erase_value]
        fin_cases t <;> norm_num [value,allocation_bundle,sum_filter,Fin.sum_univ_succ,v,A,hn20,hn21,hn20.symm,hn21.symm]
  intro n hn w
  rintro ⟨B,h,h0⟩
  have zero : value v (A false false) 0 0 = 0 := by
    norm_num [value,allocation_bundle,sum_filter,Fin.sum_univ_succ,v,A,hn20,hn21,hn20.symm,hn21.symm]
  rw [zero] at h0
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < (n : ℝ) := by linarith
  have size : ∀ t, -(100/3 : ℝ) ≤ w t ∧ w t ≤ 100/3 := by
    rintro (t|t|t) <;> simp only [w,Sum.elim_inl,Sum.elim_inr]
    all_goals constructor <;> first | (apply (le_div_iff₀ pos).2; linarith) |
      (apply (div_le_iff₀ pos).2; linarith) | norm_num
  have s : (∑ t, w t) = -95 := by
    simp [w,Fintype.sum_sum_type]
    field_simp
    ring
  linarith only [total w B size h h0,s]
