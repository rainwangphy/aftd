import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxThreeSpareShape
import AFTD.Kb.GameTheoryEconomics.EfxTwinVotesOfCompletion
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeHalfFloorReduction
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction

/-!
# efx_three_small_deletion_completion

Topic: fair_division   Node: abc385d725b0

Provenance: helper lemma. OP-7, IN-3999. For efx_twin_minimum_return, derive a three-agent completion result from efx_three_spare_shape. Compare arXiv:2612.45371 Theorems 9 and 11 and arXiv:2002.05119 Tables 3 and 4. The known seven-good loss does not have these bounds on all smaller bundles.

Three agents have strictly positive additive values on a finite pool D. A disjoint triple X in D meets given individual utility floors and leaves exactly one good unused. Each agent values every subset of D of cardinality less than the largest initial bundle size at most at her own floor. Then the agents can divide D completely in EFX at those floors. In particular one may use the initial individual receipts as floors when they satisfy the size bound.
-/

set_option maxHeartbeats 900000
namespace EfxShape
open Finset EfxTwin EfxThreeFree EfxSpare
variable {m : ℕ} {u : Rows m} {D : Bag m} {F : I → ℝ} {X Y : I → Bag m} {g : Fin m}

lemma spareOfSize (s : Shape X Y) (h : Fit u D F Y)
    (size : D.card = (∑ i, (X i).card) + 1) :
    ∃ g ∈ D, (∀ i, g ∉ Y i) ∧ ∀ b ∈ D, b = g ∨ ∃ i, b ∈ Y i := by
  classical
  obtain ⟨p,eq⟩ := s
  let U := univ.biUnion Y
  have sub : U ⊆ D := biUnion_subset.mpr fun i _ => h.2.1 i
  have count : U.card = ∑ i, (X i).card := by
    unfold U
    rw [card_biUnion (by exact fun i _ j _ ne => h.1 i j ne)]
    exact (sum_congr rfl (fun i _ => eq i)).trans (Equiv.sum_comp p (fun i => (X i).card))
  obtain ⟨g,e⟩ := card_eq_one.mp (show (D \ U).card = 1 by rw [card_sdiff_of_subset sub]; omega)
  obtain ⟨gd,free⟩ := mem_sdiff.mp (show g ∈ D \ U by simp [e])
  refine ⟨g,gd,fun i hi => free (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩),?_⟩
  intro b bd
  by_cases bu : b ∈ U
  · obtain ⟨i,_,hi⟩ := mem_biUnion.mp bu
    exact .inr ⟨i,hi⟩
  have bg : b ∈ D \ U := mem_sdiff.mpr ⟨bd,bu⟩
  exact .inl (mem_singleton.mp (e ▸ bg : b ∈ ({g} : Bag m)))

lemma enlarge (hu : ∀ i, Pos (u i)) (h : Fit u D F Y)
    (ef : ∀ i j, i ≠ j → Pass (u i) (Y i) (Y j)) (gd : g ∈ D) (free : ∀ i, g ∉ Y i)
    (tot : ∀ b ∈ D, b = g ∨ ∃ i, b ∈ Y i)
    (safe : ∃ j, ∀ i, i ≠ j → Pass (u i) (Y i) (insert g (Y j))) :
    Complete u F D := by
  obtain ⟨j,hj⟩ := safe
  obtain ⟨i,k,d⟩ : ∃ i k, Apart j i k :=
    (by unfold Apart; decide : ∀ j, ∃ i k, Apart j i k) j
  have sub := h.2.1
  have un : insert g (Y j) ∪ Y i ∪ Y k = D := by
    refine Subset.antisymm (union_subset (union_subset (insert_subset gd (sub _)) (sub _)) (sub _)) ?_
    intro b bd
    rcases tot b bd with e|⟨a,ha⟩
    · exact mem_union_left _ (mem_union_left _ (mem_insert.mpr (.inl e)))
    rcases EfxThird.all3 d.1 d.2.1 d.2.2 a with rfl|rfl|rfl
    · exact mem_union_left _ (mem_union_left _ (mem_insert_of_mem ha))
    · exact mem_union_left _ (mem_union_right _ ha)
    exact mem_union_right _ ha
  have inc := (sm (hu j)).monotone (subset_insert g (Y j))
  exact ⟨j,i,k,_,_,_,d,disjoint_insert_left.mpr ⟨free i,h.1 j i d.1⟩,
    disjoint_insert_left.mpr ⟨free k,h.1 j k d.2.1⟩,h.1 i k d.2.2,un,
    ⟨(h.2.2 j).trans inc,fun x hx => (ef j i d.1 x hx).trans inc⟩,
    fun x hx => (ef j k d.2.1 x hx).trans inc,
    ⟨h.2.2 i,hj i d.1.symm⟩,ef i k d.2.2,⟨h.2.2 k,hj k d.2.1.symm⟩,ef k i d.2.2.symm⟩

end EfxShape
open Finset EfxTwin EfxThreeFree EfxSpare EfxShape

theorem efx_three_small_deletion_completion {m : ℕ} (u : Rows m) (D : Bag m) (F : I → ℝ)
    (X : I → Bag m) (hu : ∀ i, Pos (u i)) (start : Fit u D F X)
    (size : D.card = (∑ i, (X i).card) + 1)
    (low : ∀ i j (P : Bag m), P ⊆ D → P.card < (X j).card → EfxTwin.V (u i) P ≤ F i) :
    Complete u F D := by
  obtain ⟨Y,s,h,safe⟩ := efx_three_spare_shape u D X start.1 start.2.1
  obtain ⟨g,gd,free,tot⟩ := spareOfSize s h size
  have pay : Fit u D F Y := ⟨h.1,h.2.1,fun i => (start.2.2 i).trans (h.2.2 i)⟩
  refine enlarge hu pay ?_ gd free tot (safe _ gd free)
  obtain ⟨p,eq⟩ := s
  intro i j _ x hx
  exact (low i (p j) _ ((erase_subset _ _).trans (h.2.1 j))
    ((card_erase_lt_of_mem hx).trans_eq (eq j))).trans (pay.2.2 i)
