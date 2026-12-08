import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanFallLevelHasUnreservedDescent
import AFTD.Kb.Tcs.RecamanFloorAreaCharge
import AFTD.Kb.Tcs.RecamanLevelArea
import AFTD.Kb.Tcs.RecamanShallowAreaPartialMatching
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.RecamanExactAreaCharge
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# recaman_deep_singleton_unreserved_band_descent

Topic: combinatorics   Node: b55f87e48193

Provenance: original. Related work: OP-2872, https://arxiv.org/html/2612.03291v1, §§5 and 7. The cumulative height label is from the source.

Each deep witnessed rise has an unreserved descent in its latest window, within one unit of its height, after reserving all shallow charges of the walk.
-/

theorem recaman_deep_singleton_unreserved_band_descent {N : ℕ} (u : Fin (N+1) → ℤ)
    (hu : finite_walk N u) (t : Fin N) (ht : t ∈ finite_walk_witnessed_up_steps u)
    (deep : t ∉ recaman_shallow_witness_targets u) :
    ∃ d ∈ finite_walk_down_steps u, d ∉ (recaman_shallow_witness_targets u).image (recaman_shallow_area_assignment u) ∧
      d < t ∧ |u d.castSucc-u t.castSucc| ≤ 1 ∧ ∀ s, finite_walk_witness u s t → s ≤ d.castSucc := by
  classical
  let S := Finset.univ.filter (fun s => finite_walk_witness u s t)
  obtain ⟨sw,ws⟩ := (Finset.mem_filter.mp ht).2.2
  have hm : S.Nonempty := ⟨sw,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ws⟩⟩
  let s := S.max' hm
  have w : finite_walk_witness u s t := (Finset.mem_filter.mp (Finset.max'_mem S hm)).2
  have last (z : Fin (N+1)) (hz : finite_walk_witness u z t) : z ≤ s :=
    Finset.le_max' S z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
  let r := u s
  have hh : u t.castSucc = r+1 := w.2.1
  by_cases big : ∃ i j : Fin (N+1), s ≤ i ∧ i ≤ j ∧ j ≤ t.castSucc ∧
      (u i = r+1 ∨ u i = r+2) ∧ u j+3 ≤ u i
  · obtain ⟨i,j,si,ij,jt,lev,fall⟩ := big
    obtain ⟨d,id,dj,hd,down,free⟩ := recaman_fall_level_has_unreserved_descent u hu i j ij (u i) le_rfl fall
    refine ⟨d,down,free,Fin.castSucc_lt_castSucc_iff.mp (dj.trans_le jt),?_,fun z hz => (last z hz).trans (si.trans id)⟩
    rw [hd,hh]
    rcases lev with h | h <;> rw [h,abs_le] <;> omega
  · obtain ⟨d,sd,dt,hd,down,key⟩ := recaman_floor_area_charge u hu s t w (by
      intro i j si ij jt eq
      by_contra! low
      exact big ⟨i,j,si,ij,jt,Or.inl eq,by dsimp [r] at *; omega⟩)
    have wd : finite_walk_witness u d.castSucc t := by
      have e := recaman_level_area_difference u (u s) (Fin.castSucc_lt_castSucc_iff.mpr dt).le
      refine ⟨Fin.castSucc_lt_castSucc_iff.mpr dt,?_,?_⟩
      · rw [hd]; exact w.2.1
      · rw [hd]; omega
    have ds : d.castSucc = s := le_antisymm (last _ wd) sd
    refine ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hd]; exact down⟩,?_,dt,?_,fun z hz => (last z hz).trans sd⟩
    · intro taken
      obtain ⟨v,hv,vd⟩ := Finset.mem_image.mp taken
      have edge := (recaman_shallow_area_partial_matching u hu).2 v hv
      rw [vd] at edge
      obtain ⟨wv,m,wm,mlast,localDepth⟩ := Finset.mem_filter.mp hv
      have ms : m ≤ s := ds ▸ edge.2.2.2.1 m wm
      rcases lt_or_ge v t with vt | tv
      · have level : u v.castSucc = r+1 := by have := edge.2.1; dsimp [r]; omega
        have up := (Finset.mem_filter.mp wv).2.1
        have up' : u v.succ = r+2 := by omega
        have sdv : s ≤ v.castSucc := by simpa only [← ds] using (Fin.castSucc_lt_castSucc_iff.mpr edge.2.2.1).le
        have sv : s ≤ v.succ := sdv.trans (Fin.castSucc_le_succ _)
        have gap := recaman_level_area_separation u r vt level up' (by
          intro j vj jt
          by_contra! low
          exact big ⟨v.succ,j,sv,vj,jt.le,Or.inr up',by omega⟩)
        have vk := edge.2.2.2.2
        have lv : u v.castSucc-1=r := by omega
        rw [lv] at vk
        change recaman_level_area u r d.castSucc = recaman_level_area u r t.castSucc+1 at key
        omega
      · apply deep
        refine Finset.mem_filter.mpr ⟨ht,s,w,last,?_⟩
        intro i j si ij jt
        exact localDepth i j (ms.trans si) ij (jt.trans (Fin.castSucc_le_castSucc_iff.mpr tv))
    · rw [hd,w.2.1,abs_le]; omega
