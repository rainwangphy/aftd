import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# recaman_height_band_covers_span

Topic: combinatorics   Node: 45a7e5a9c971

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, Sections 5, 7 and 9. The area witness comes from the finite sign walk problem. The height-band reduction and bounded-cost excursion calculation are original.

For any finite integer sequence confined to heights a through a+k+2, one width-k band inequality, counting witnessed rises from a+2 through a+k+1 and descents from a+1 through a+k+2, implies that the total number of witnessed rises is at most the total number of descents.
-/

theorem recaman_height_band_covers_span (k N : Nat) (a : Int) (u : Fin (N+1) → Int)
    (range : ∀ i,a≤u i ∧ u i≤a+k+2)
    (band : ((finite_walk_witnessed_up_steps u).filter (fun t => a+2≤u t.castSucc ∧ u t.castSucc≤a+k+1)).card ≤
      ((finite_walk_down_steps u).filter (fun t => a+1≤u t.castSucc ∧ u t.castSucc≤a+k+2)).card) :
    (finite_walk_witnessed_up_steps u).card≤(finite_walk_down_steps u).card := by
  classical
  have allW : (finite_walk_witnessed_up_steps u).filter (fun t => a+2≤u t.castSucc ∧ u t.castSucc≤a+k+1)=
      finite_walk_witnessed_up_steps u := by
    apply Finset.filter_true_of_mem
    intro t ht
    obtain ⟨up,s,_,height,area⟩:=(Finset.mem_filter.mp ht).2
    refine ⟨?_,by have := (range t.succ).2; omega⟩
    by_contra! bad
    have hs : u s≤a := by omega
    have nonneg : 0≤∑ z∈Finset.Ico s t.castSucc,(u z-u s) :=
      Finset.sum_nonneg fun z _ => sub_nonneg.mpr (hs.trans (range z).1)
    omega
  rw [allW] at band
  exact band.trans (Finset.card_le_card (Finset.filter_subset _ _))
