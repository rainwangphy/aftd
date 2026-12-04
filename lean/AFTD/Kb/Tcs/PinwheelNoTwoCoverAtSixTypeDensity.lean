import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelCoverSchedulable
import AFTD.Kb.Tcs.PinwheelCoverIntegerFoldingPotential
import AFTD.Kb.Tcs.PinwheelScaleNineCalendarCapacities
import AFTD.Kb.Tcs.PinwheelScaleNineCoverBoxCheck
import AFTD.Kb.Tcs.PinwheelScaleNineCoverBoxAritiesOneThrough17
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# pinwheel_no_two_cover_at_six_type_density

Topic: algorithms   Node: 2539a795b9ab

Provenance: helper lemma. General no-period-two step toward OP-2742, arXiv:2612.00099, Conjecture 8.1. Integer folding and the finite-calendar experiments in campaign session IN-1471.

An arbitrary finite instance, with every period at least three and density at least 30221/24480, admits a covering schedule. The number of distinct periods is unrestricted.
-/

section
set_option autoImplicit false
namespace PinwheelBoxes2742
open PinwheelIntegerFold

noncomputable def slotFor {n : ℕ} (a : Fin n→ℕ) (i : Fin n) : Slots (bagOf a) :=
  let e := Fintype.equivFinOfCardEq (count_bagOf a (a i))
  ⟨(a i,(e ⟨i,rfl⟩).val),(e ⟨i,rfl⟩).isLt⟩
theorem slot_section {n : ℕ} (a : Fin n→ℕ) (i : Fin n) : labelled a (slotFor a i)=i := by
  let e:=Fintype.equivFinOfCardEq (count_bagOf a (a i))
  let v : {j : Fin n // a j=a i} := ⟨i,rfl⟩
  change (e.symm (e v)).val=i
  exact congrArg Subtype.val (e.symm_apply_apply v)
theorem from_labelled {n : ℕ} (a : Fin n→ℕ) (sc : pinwheel_cover_schedulable a) : covers (bagOf a) := by
  apply PinwheelAlternate.transport (a:=a) (b:=fun z : Slots (bagOf a)=>z.val.1) (slotFor a) _ (fun _=>le_rfl) sc
  exact Function.LeftInverse.injective (slot_section a)

theorem bag_get (l : List ℕ) : bagOf l.get=(l : Multiset ℕ) := by
  simp [bagOf,List.ofFn_get]

theorem many {n : ℕ} (a : Fin n→ℕ) (hn : 18 ≤ n) (ub : ∀i,a i ≤ 18) : pinwheel_cover_schedulable a := by
  let f (t : ℕ) : Fin n := ⟨t%18,by have h:=Nat.mod_lt t (by decide : 0 < 18);omega⟩
  refine ⟨f,?_⟩
  intro t u lt eq
  have same:=congrArg Fin.val eq
  change t%18=u%18 at same
  have tt:=Nat.mod_add_div t 18
  have uu:=Nat.mod_add_div u 18
  have bound:=ub (f t)
  omega

theorem generic (lookup : ℕ→Option (List ℕ)) (words : ∀i cap,lookup i=some cap→pinwheel_cover_schedulable cap.get)
    (rows : ∀n,0 < n → n < 18 → ∃tree,verify (n:=n) lookup (fun _=>3) (fun _=>18) tree=true)
    {n : ℕ} (a : Fin n→ℕ) (pos : ∀i,3 ≤ a i) (den : threshold ≤ ∑i,(1:ℚ)/(a i:ℚ)) :
    pinwheel_cover_schedulable a := by
  by_contra bad
  obtain ⟨b,range,bc,hb⟩:=labelled_obstruction a pos bad 9 (by decide)
  have pp : 0 ≤ pot 9 (peak (bagOf a)) := by unfold pot; positivity
  have target : threshold ≤ score 9 b := den.trans ((le_add_of_nonneg_right pp).trans hb)
  let l:=b.sort (· ≤ ·)
  have be : bagOf l.get=b := (bag_get l).trans (Multiset.sort_eq b _)
  have ord : Monotone l.get := by
    intro i j ij
    rcases lt_or_eq_of_le ij with h|h
    · exact (List.pairwise_iff_get.mp (Multiset.pairwise_sort b _)) i j h
    · exact h ▸ le_rfl
  have bounds (i : Fin l.length) : 3 ≤ l.get i ∧ l.get i ≤ 18 := by
    apply range; exact (Multiset.mem_sort ..).mp (List.get_mem _ i)
  apply bc
  rw [←be]
  apply from_labelled
  by_cases large : 18 ≤ l.length
  · exact many _ large (fun i=>(bounds i).2)
  have nz : 0 < l.length := by
    by_contra! h
    have le : l=[] := List.eq_nil_of_length_eq_zero (by omega)
    have zero : b=0 := by rw [←Multiset.sort_eq b (· ≤ ·)]; change (l:Multiset ℕ)=0; simp [le]
    norm_num [zero,score,total,pot,peak,threshold] at target
  obtain ⟨tree,checked⟩:=rows l.length nz (by omega)
  exact sound lookup words l.get ord (by rwa [be]) tree _ _ (fun _=>by decide) (fun i=>(bounds i).1) (fun i=>(bounds i).2) checked
end PinwheelBoxes2742
end

section
set_option autoImplicit false
namespace PinwheelSixCover2742
open PinwheelBoxes2742 PinwheelSixCatalogue2742
theorem of_certificates (rows : ∀n,0 < n → n < 18 →
    ∃tree,verify (n:=n) catalogue.lookup (fun _=>3) (fun _=>18) tree=true)
    {n : ℕ} (a : Fin n→ℕ) (pos : ∀i,3 ≤ a i) (mass : (30221:ℝ)/24480 ≤ ∑i,(1:ℝ)/a i) :
    pinwheel_cover_schedulable a := by
  apply generic catalogue.lookup (catalogue.calendar catalogue_ok) rows a pos
  apply (Rat.cast_le (K:=ℝ)).mp
  simpa [threshold] using mass
end PinwheelSixCover2742
end

theorem pinwheel_no_two_cover_at_six_type_density {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 3 ≤ a i)
    (h : (30221 : ℝ)/24480 ≤ ∑ i, (1 : ℝ)/a i) : pinwheel_cover_schedulable a := by
  apply PinwheelSixCover2742.of_certificates _ a ha h
  intro m pos ub
  exact pinwheel_scale_nine_cover_box_arities_one_through_17 m pos (by omega)
