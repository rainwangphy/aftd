import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# recaman_higher_earlier_window_downcrossing

Topic: combinatorics   Node: da87dfc94318

Provenance: helper lemma. arXiv:2612.03291, Conjecture 7.3

If a later witnessed up-step is one level higher and its shortest witness window starts earlier, a band-one eligible descent for it occurs before the earlier witness window starts.
-/

lemma recaman_higher_earlier_window_downcrossing_helper (N : ℕ) (u : Fin (N + 1) → ℤ) (hu : finite_walk N u)
    (sb sa : Fin (N + 1)) (hstarts : sb < sa) (hsa : u sa < u sb) :
    ∃ j : Fin N, sb ≤ j.castSucc ∧ j.castSucc < sa ∧
      u j.castSucc = u sb ∧ u j.succ = u sb - 1 := by
  let P : ℕ → Prop := fun k => ∃ hk : k < N + 1, sb.val ≤ k ∧ u ⟨k, hk⟩ < u sb
  have hex : ∃ k, P k := ⟨sa.val, sa.isLt, le_of_lt hstarts, hsa⟩
  let k := Nat.find hex
  have hkspec := Nat.find_spec hex
  rcases hkspec with ⟨hk, hsb_le, hku⟩
  have hmin : ∀ m < k, ¬ P m := fun m hm => Nat.find_min hex hm
  have h_ne : k ≠ sb.val := by
    intro hk_eq
    have : (⟨k, hk⟩ : Fin (N + 1)) = sb := Fin.ext hk_eq
    rw [this] at hku
    exact lt_irrefl _ hku
  have h_gt : sb.val < k := by omega
  let j_val := k - 1
  have hj_val_eq : k = j_val + 1 := by omega
  have hsa_le : k ≤ sa.val := Nat.find_min' hex ⟨sa.isLt, le_of_lt hstarts, hsa⟩
  have hj_lt_N : j_val < N := by
    have hsa_lt : sa.val < N + 1 := sa.isLt
    omega
  let j : Fin N := ⟨j_val, hj_lt_N⟩
  have hj_succ : j.succ = ⟨k, hk⟩ := by
    ext
    exact hj_val_eq.symm
  have hj_cast : j.castSucc = ⟨j_val, by omega⟩ := rfl
  have hj_not_P : ¬ P j_val := hmin j_val (by omega)
  have hj_ge : u j.castSucc ≥ u sb := by
    by_contra! hlt
    apply hj_not_P
    exact ⟨by omega, by omega, hlt⟩
  have hstep := hu j
  have hj_succ_u : u j.succ < u sb := by
    rw [hj_succ]
    exact hku
  have hj_eq : u j.castSucc = u sb := by
    rcases hstep with h | h
    · omega
    · omega
  have hj_succ_eq : u j.succ = u sb - 1 := by
    rcases hstep with h | h
    · omega
    · omega
  have hj_sb_le : sb ≤ j.castSucc := by
    show sb.val ≤ j.val
    change sb.val ≤ j_val
    omega
  have hj_sa_lt : j.castSucc < sa := by
    show j.val < sa.val
    change j_val < sa.val
    omega
  exact ⟨j, hj_sb_le, hj_sa_lt, hj_eq, hj_succ_eq⟩

theorem recaman_higher_earlier_window_downcrossing
    (N : ℕ) (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (a b : Fin N) (sa sb : Fin (N+1))
    (hwa : finite_walk_witness u sa a) (hwb : finite_walk_witness u sb b)
    (hab : a < b) (hshort : ∀ s, finite_walk_witness u s b → s ≤ sb)
    (hstarts : sb < sa) (hgap : u b.castSucc = u a.castSucc + 1) :
    ∃ j : Fin N, sb ≤ j.castSucc ∧ j.castSucc < sa ∧
      j ∈ finite_walk_down_steps u ∧ j < b ∧
      |u j.castSucc - u b.castSucc| ≤ (1 : ℤ) ∧
      ∀ s, finite_walk_witness u s b → s ≤ j.castSucc := by
  have hsa_lt_sb : u sa < u sb := by
    have h1 := hwa.2.1
    have h2 := hwb.2.1
    omega
  obtain ⟨j, hj_sb, hj_sa, hj_u, hj_succ_u⟩ :=
    recaman_higher_earlier_window_downcrossing_helper N u hu sb sa hstarts hsa_lt_sb
  refine ⟨j, hj_sb, hj_sa, ?_, ?_, ?_, ?_⟩
  · simp [finite_walk_down_steps]
    rw [hj_u, hj_succ_u]
  · have h1 := hwa.1
    have hj_val : j.val < sa.val := hj_sa
    have h1_val : sa.val < a.val := h1
    have hab_val : a.val < b.val := hab
    show j.val < b.val
    omega
  · rw [hj_u, hwb.2.1]
    norm_num
  · intro s hs
    exact le_trans (hshort s hs) hj_sb
