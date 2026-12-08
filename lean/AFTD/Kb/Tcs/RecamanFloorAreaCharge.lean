import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanLevelArea
import AFTD.Kb.Tcs.RecamanNestedWitnessAreaBalance
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# recaman_floor_area_charge

Topic: combinatorics   Node: 3a8843b8a619

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §§5 and 7. The cumulative height label is from the source.

For a witness at height r, assume that after any visit to r+1 within the window the path stays at least r−1 through its end. There is a descent from r inside the window at the same cumulative r-area as the witness start.
-/

theorem recaman_level_area_difference {N : ℕ} (u : Fin (N+1) → ℤ) (r : ℤ) {i j : Fin (N+1)} (le : i ≤ j) :
    recaman_level_area u r j = recaman_level_area u r i + ∑ k ∈ Finset.Ico i j, (u k-r) :=
  (recaman_nested_witness_area_balance_sum_Ico_split _ (Fin.zero_le i) le).symm

theorem recaman_level_area_step {N : ℕ} (u : Fin (N+1) → ℤ) (r : ℤ) (i : Fin N) :
    recaman_level_area u r i.succ = recaman_level_area u r i.castSucc + (u i.castSucc-r) := by
  rw [recaman_level_area_difference u r (Fin.castSucc_le_succ i)]
  have e : Finset.Ico i.castSucc i.succ = {i.castSucc} := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_singleton, Fin.le_def, Fin.lt_def, Fin.ext_iff,
      Fin.val_succ, Fin.val_castSucc]
    omega
  rw [e, Finset.sum_singleton]

theorem recaman_floor_area_charge {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (s : Fin (N+1)) (t : Fin N) (w : finite_walk_witness u s t)
    (shallow : ∀ i j : Fin (N+1), s ≤ i → i ≤ j → j ≤ t.castSucc → u i = u s+1 → u s-1 ≤ u j) :
    ∃ d : Fin N, s ≤ d.castSucc ∧ d < t ∧ u d.castSucc = u s ∧
      u d.succ = u s-1 ∧ recaman_level_area u (u s) d.castSucc = recaman_level_area u (u s) t.castSucc+1 := by
  let r := u s
  let A := recaman_level_area u r
  have st := w.1
  have atEnd : A t.castSucc = A s-1 := by
    change recaman_level_area u (u s) t.castSucc = _
    rw [recaman_level_area_difference u (u s) st.le, w.2.2]
    rfl
  let b : Fin N := ⟨s.val, by have st' : s.val < t.val := st; omega⟩
  have bs : b.castSucc = s := Fin.ext rfl
  rcases hu b with up | down
  · have up' : u b.succ = r+1 := by simpa [bs, r] using up
    have Ab : A b.succ = A s := by
      change recaman_level_area u r b.succ = _
      rw [recaman_level_area_step, bs]
      dsimp [r, A]
      ring
    let L := Finset.univ.filter (fun j : Fin (N+1) => b.succ ≤ j ∧ j ≤ t.castSucc ∧ A j < A s)
    have bt : b.succ ≤ t.castSucc := by change s.val+1 ≤ t.val; exact st
    have memT : t.castSucc ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,bt,le_rfl,by omega⟩
    let z := L.min' ⟨_,memT⟩
    have mz : z ∈ L := Finset.min'_mem _ _
    obtain ⟨bz,zt,az⟩ := (Finset.mem_filter.mp mz).2
    have bz' : b.succ < z := lt_of_le_of_ne bz (by intro e; rw [←e, Ab] at az; omega)
    let k : Fin N := ⟨z.val-1, by have := z.isLt; omega⟩
    have zk : k.succ = z := Fin.ext (by have l : b.val+1 < z.val := bz'; dsimp [k]; omega)
    have bk : b.succ ≤ k.castSucc := by
      have l : b.val+1 < z.val := bz'
      change b.val+1 ≤ z.val-1; omega
    have kz : k.castSucc < z := by simpa only [← zk] using (show k.castSucc < k.succ from Fin.castSucc_lt_succ)
    have ak : A s ≤ A k.castSucc := by
      by_contra! h
      have mk : k.castSucc ∈ L :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,bk, (le_of_lt kz).trans zt,h⟩
      exact (not_lt_of_ge (Finset.min'_le _ _ mk)) kz
    have sb : s ≤ b.succ := by rw [←bs]; exact Fin.castSucc_le_succ _
    have uk := shallow b.succ k.castSucc sb bk (le_trans kz.le zt) up'
    have stepK : A z = A k.castSucc + (u k.castSucc - r) := zk ▸ recaman_level_area_step u r k
    have hk : u k.castSucc = r-1 := by omega
    have valK : A k.castSucc = A s := by omega
    have bk' : b.succ < k.castSucc := lt_of_le_of_ne bk (by
      intro e
      rw [←e, up'] at hk
      omega)
    let d : Fin N := ⟨k.val-1, by have := k.isLt; omega⟩
    have dk : d.succ = k.castSucc := Fin.ext (by
      have l : b.val+1 < k.val := bk'; dsimp [d]; omega)
    have bd : b.succ ≤ d.castSucc := by
      have l : b.val+1 < k.val := bk'
      change b.val+1 ≤ k.val-1; omega
    have dt : d.castSucc < t.castSucc :=
      lt_of_lt_of_le (show d.castSucc < d.succ from Fin.castSucc_lt_succ) (by simpa only [dk] using le_trans kz.le zt)
    have ud := shallow b.succ d.castSucc sb bd dt.le up'
    have walk := hu d
    rw [dk] at walk
    have hd : u d.castSucc = r := by rcases walk with h | h <;> omega
    have areaD := recaman_level_area_step u r d
    rw [dk, hd] at areaD
    refine ⟨d,sb.trans bd,Fin.castSucc_lt_castSucc_iff.mp dt,hd,by simpa only [dk] using hk,?_⟩
    change A d.castSucc = A t.castSucc+1
    change A k.castSucc = A d.castSucc + (r-r) at areaD
    omega
  · exact ⟨b,bs.ge,by change s.val < t.val; exact st,congrArg u bs,
      by simpa [bs] using down,by change A b.castSucc = A t.castSucc+1; rw [bs]; omega⟩
