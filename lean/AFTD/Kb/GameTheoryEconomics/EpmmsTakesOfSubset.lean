import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.PairwiseMaximinShare
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitMixedPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsFailureIffDoubleSplit

/-!
# epmms_takes_of_subset

Topic: fair_division   Node: b83d3d32bd66

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515 Section 6 and arXiv:2612.28336 Section 3. Maximizing the split pieces for the three-agent insertion step.

For a nonnegative additive voter, every superset of an accepted bundle remains accepted. In a witnessing partition move the extra goods into that bundle. In any putative violating split of the enlarged pair, delete the moved goods and assign any unallocated goods of the original pair to one side. Both parts lose at most the total added value, contradicting the original witness.
-/

set_option maxHeartbeats 1800000
open Finset E3130

theorem epmms_takes_of_subset {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ k g, 0 ≤ u k g) (a : Fin n) (A B : E3130.Goods m)
    (sub : A ⊆ B) (h : E3130.takes u a A) : E3130.takes u a B := by
  classical
  obtain ⟨x,hx,t,e,all⟩ := h
  let y := fun j => if j = t then B else x j \ B
  have p : part y := by
    constructor
    · intro i j ij
      by_cases it : i = t
      · have jt : j ≠ t := fun z => ij (it.trans z.symm)
        simpa only [y,if_pos it,if_neg jt] using (disjoint_sdiff : Disjoint B (x j \ B))
      by_cases jt : j = t
      · simpa only [y,if_neg it,if_pos jt] using (sdiff_disjoint : Disjoint (x i \ B) B)
      simpa only [y,if_neg it,if_neg jt] using
        (hx.1 i j ij).mono (show x i \ B ⊆ x i from sdiff_subset) (show x j \ B ⊆ x j from sdiff_subset)
    apply eq_univ_of_forall
    intro g
    by_cases gb : g ∈ B
    · exact mem_biUnion.mpr ⟨t,mem_univ _,by simpa [y] using gb⟩
    obtain ⟨j,_,gj⟩ := mem_biUnion.mp (show g ∈ univ.biUnion x by rw [hx.2]; simp)
    have jt : j ≠ t := by rintro rfl; rw [e] at gj; exact gb (sub gj)
    exact mem_biUnion.mpr ⟨j,mem_univ _,by simpa [y,jt] using mem_sdiff.mpr ⟨gj,gb⟩⟩
  refine ⟨y,p,t,by simp [y],?_⟩
  intro j
  by_cases jt : j = t
  · simpa [y,jt] using own _ (hu a) B
  have dj : Disjoint A (x j) := by rw [← e]; exact hx.1 t j (Ne.symm jt)
  have dj' : Disjoint B (y j) := by simpa [y,jt] using (disjoint_sdiff : Disjoint B (x j \ B))
  have sm : y j ⊆ x j := by simp [y,jt]
  apply Fill.expand (hu a) _ sub dj'
  by_contra z
  obtain ⟨P,hp,Q,hq,l,r⟩ := (epmms_failure_iff_double_split _ _ _ (dj.mono_right sm)).mp z
  exact (epmms_failure_iff_double_split _ _ _ dj).mpr
    ⟨P,hp,Q,hq.trans sm,l,r.trans_le (worth_mon _ (hu a) (sdiff_subset_sdiff sm Subset.rfl))⟩ (all j)
