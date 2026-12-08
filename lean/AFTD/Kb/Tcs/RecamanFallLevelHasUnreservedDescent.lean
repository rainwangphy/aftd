import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.Tcs.RecamanShallowAreaPartialMatching
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanExactAreaCharge
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.RecamanLevelArea
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# recaman_fall_level_has_unreserved_descent

Topic: combinatorics   Node: 99dd9a4f1664

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §§5 and 7. The cumulative height label is from the source.

For any fall across at least three levels and any level q from three above the trough up to the initial height, there is an unreserved descent from q during that fall.
-/

theorem recaman_fall_level_has_unreserved_descent {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (i j : Fin (N+1)) (ij : i ≤ j) (q : ℤ) (hi : q ≤ u i) (fall : u j+3 ≤ q) :
    ∃ d : Fin N, i ≤ d.castSucc ∧ d.castSucc < j ∧ u d.castSucc = q ∧
      d ∈ finite_walk_down_steps u ∧
      d ∉ (recaman_shallow_witness_targets u).image (recaman_shallow_area_assignment u) := by
  classical
  let K := (Finset.Icc i j).filter (fun z => q ≤ u z)
  have mi : i ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,ij⟩,hi⟩
  let k := K.max' ⟨_,mi⟩
  have mk : k ∈ K := Finset.max'_mem _ _
  obtain ⟨kk,uk⟩ := Finset.mem_filter.mp mk
  obtain ⟨ik,kj⟩ := Finset.mem_Icc.mp kk
  have lt : k < j := lt_of_le_of_ne kj (by intro e; change q ≤ u k at uk; rw [e] at uk; omega)
  let d : Fin N := ⟨k.val, by have := j.isLt; have := Fin.lt_iff_val_lt_val.mp lt; omega⟩
  have dk : d.castSucc = k := Fin.ext rfl
  have later (z : Fin (N+1)) (kz : k < z) (zj : z ≤ j) : u z < q := by
    by_contra! h
    have mz : z ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ik.trans kz.le,zj⟩,h⟩
    exact (not_lt_of_ge (Finset.le_max' K z mz)) kz
  have kd : k < d.succ := by simpa only [dk] using (show d.castSucc < d.succ from Fin.castSucc_lt_succ)
  have dlow := later _ kd (show d.succ ≤ j from lt)
  have walk := hu d
  rw [dk] at walk
  have hd : u k = q := by rcases walk with h | h <;> omega
  have down : u d.succ = u k-1 := by rcases walk with h | h <;> omega
  refine ⟨d,by simpa only [dk] using ik,by simpa only [dk] using lt,by simpa only [dk] using hd,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [dk] using down⟩,?_⟩
  intro bad
  obtain ⟨t,ht,e⟩ := Finset.mem_image.mp bad
  have edge := (recaman_shallow_area_partial_matching u hu).2 t ht
  rw [e] at edge
  have kt : k < t.castSucc := dk ▸ Fin.castSucc_lt_castSucc_iff.mpr edge.2.2.1
  have height := edge.2.1
  rw [dk] at height
  have jt : j < t.castSucc := by
    by_contra! h
    have := later _ kt h
    omega
  obtain ⟨_,s,w,_,sh⟩ := Finset.mem_filter.mp ht
  have sd := edge.2.2.2.1 s w
  rw [dk] at sd
  have := sh k j sd kj jt.le
  omega
