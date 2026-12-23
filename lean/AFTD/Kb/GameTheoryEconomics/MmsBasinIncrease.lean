import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsReroot
import AFTD.Kb.GameTheoryEconomics.MmsBasinMem
import AFTD.Kb.GameTheoryEconomics.MmsBasin

/-!
# mms_basin_increase

Topic: fair_division   Node: b9a2c059e0da

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

If i and j are distinct fixed points, the new basin of i after rerooting at i is strictly larger than the old basin of j.
-/

theorem mms_basin_increase {n : ℕ} {f : Fin n → Fin n} {i j : Fin n}
    (hi : f i = i) (hj : f j = j) (he : j ≠ i) :
    (mms_basin f j).card < (mms_basin (mms_reroot i f) i).card := by
  have fixed (k : ℕ) : f^[k] i = i := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply,hi,ih]
  have turn (k : ℕ) (x : Fin n) (hx : f^[k] x = j) :
      ∃ l : ℕ, (mms_reroot i f)^[l] x = i := by
    induction k generalizing x with
    | zero =>
      change x = j at hx
      subst x
      exact ⟨1,by simp [mms_reroot,hj]⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hx
      by_cases hfix : f x = x
      · exact ⟨1,by simp [mms_reroot,hfix]⟩
      have hne : f x ≠ i := by
        intro e
        rw [e,fixed] at hx
        exact he hx.symm
      have hs : mms_reroot i f x = f x := Equiv.swap_apply_of_ne_of_ne hfix hne
      obtain ⟨l,hl⟩ := ih _ hx
      exact ⟨l+1,by rw [Function.iterate_succ_apply,hs,hl]⟩
  apply Finset.card_lt_card
  constructor
  · intro x hx
    obtain ⟨k,hk⟩ := mms_basin_mem.mp hx
    exact mms_basin_mem.mpr (turn k x hk)
  · intro hsub
    obtain ⟨k,hk⟩ := mms_basin_mem.mp (hsub (mms_basin_mem.mpr ⟨0,rfl⟩))
    exact he (hk.symm.trans (fixed k))
