import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanExactAreaCharge
import AFTD.Kb.Tcs.RecamanFloorAreaCharge
import AFTD.Kb.Tcs.RecamanLevelArea
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# recaman_shallow_area_partial_matching

Topic: combinatorics   Node: 3534884a26e3

Provenance: original. Related work: OP-2872, https://arxiv.org/html/2612.03291v1, §§5 and 7. The cumulative height label is from the source.

In every finite sign walk, the shallow witnessed rises inject into the descents via the exact-area assignment. Each assigned descent is in the shortest window and one level below the target.
-/

theorem recaman_shallow_window_area_charge {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (s : Fin (N+1)) (t : Fin N) (w : finite_walk_witness u s t)
    (shallow : ∀ i j : Fin (N+1), s ≤ i → i ≤ j → j ≤ t.castSucc → u i ≤ u j+2) :
    ∃ d : Fin N, s ≤ d.castSucc ∧ d < t ∧ u d.castSucc = u s ∧
      u d.succ = u s-1 ∧ recaman_level_area u (u s) d.castSucc = recaman_level_area u (u s) t.castSucc+1 := by
  apply recaman_floor_area_charge u hu s t w
  intro i j si ij jt eq
  have := shallow i j si ij jt
  omega

theorem recaman_level_area_separation {N : ℕ} (u : Fin (N+1) → ℤ) (r : ℤ) {a b : Fin N}
    (ab : a < b) (ha : u a.castSucc = r+1) (up : u a.succ = r+2)
    (floor : ∀ j : Fin (N+1), a.succ ≤ j → j < b.castSucc → r ≤ u j) :
    recaman_level_area u r a.castSucc < recaman_level_area u r b.castSucc := by
  have le : a.succ ≤ b.castSucc := ab
  have nn : 0 ≤ ∑ j ∈ Finset.Ico a.succ b.castSucc, (u j-r) :=
    Finset.sum_nonneg (fun j hj => sub_nonneg.mpr (floor j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2))
  rw [recaman_level_area_difference u r le, recaman_level_area_step, ha]
  omega

theorem recaman_shallow_area_partial_matching {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) :
    Set.InjOn (recaman_shallow_area_assignment u) (recaman_shallow_witness_targets u : Set (Fin N)) ∧
    ∀ t ∈ recaman_shallow_witness_targets u, recaman_exact_area_charge u t (recaman_shallow_area_assignment u t) := by
  classical
  let T := recaman_shallow_witness_targets u
  have details (t : Fin N) (ht : t ∈ T) :
      t ∈ finite_walk_witnessed_up_steps u ∧ ∃ s, finite_walk_witness u s t ∧
      (∀ z, finite_walk_witness u z t → z ≤ s) ∧
      ∀ i j, s ≤ i → i ≤ j → j ≤ t.castSucc → u i ≤ u j + 2 := (Finset.mem_filter.mp ht)
  have edges (t : Fin N) (ht : t ∈ T) : recaman_exact_area_charge u t (recaman_shallow_area_assignment u t) := by
    obtain ⟨_,s,w,last,shallow⟩ := details t ht
    obtain ⟨d,sd,dt,hd,down,key⟩ := recaman_shallow_window_area_charge u hu s t w shallow
    have level : u t.castSucc-1 = u s := by have := w.2.1; omega
    have de : recaman_exact_area_charge u t d :=
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hd]; exact down⟩,hd.trans level.symm,dt,
       fun z hz => (last z hz).trans sd,by simpa only [level] using key⟩
    let S := Finset.univ.filter (fun d => recaman_exact_area_charge u t d)
    have ne : S.Nonempty := ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,de⟩⟩
    have hm : recaman_exact_area_charge u t (S.max' ne) := (Finset.mem_filter.mp (Finset.max'_mem S ne)).2
    change recaman_exact_area_charge u t (if yes : S.Nonempty then S.max' yes else t)
    rw [dif_pos ne]
    exact hm
  have no (a b : Fin N) (ha : a ∈ T) (hb : b ∈ T) (lt : a < b)
      (e : recaman_shallow_area_assignment u a = recaman_shallow_area_assignment u b) : False := by
    have A := edges a ha
    have B := edges b hb
    have heights := A.2.1
    rw [e,B.2.1] at heights
    let r := u b.castSucc-1
    have h1 : u a.castSucc = r+1 := by dsimp [r]; omega
    have upa := (Finset.mem_filter.mp (details a ha).1).2.1
    have h2 : u a.succ = r+2 := by omega
    obtain ⟨_,s,w,_,shallow⟩ := details b hb
    have sd := B.2.2.2.1 s w
    rw [←e] at sd
    have da := Fin.castSucc_lt_castSucc_iff.mpr A.2.2.1
    have start : s ≤ a.succ := sd.trans (da.le.trans (Fin.castSucc_le_succ _))
    have gap := recaman_level_area_separation u r lt h1 h2 (fun j le hj => by
      have := shallow _ _ start le hj.le
      omega)
    have akey := A.2.2.2.2
    have bkey := B.2.2.2.2
    rw [e, ←heights] at akey
    change recaman_level_area u (u b.castSucc-1) a.castSucc <
      recaman_level_area u (u b.castSucc-1) b.castSucc at gap
    omega
  refine ⟨?_,edges⟩
  intro a ha b hb eq
  rcases lt_trichotomy a b with h | h | h
  · exact (no a b ha hb h eq).elim
  · exact h
  · exact (no b a hb ha h eq.symm).elim
