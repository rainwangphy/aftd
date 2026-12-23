import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsRerootInvolutive
import AFTD.Kb.GameTheoryEconomics.MmsBasinIncrease
import AFTD.Kb.GameTheoryEconomics.MmsBasin
import AFTD.Kb.GameTheoryEconomics.MmsReroot

/-!
# mms_basin_choice

Topic: fair_division   Node: 26cc6f49c4bd

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

For n positive there is a choice of a label G(f) for every self-map of Fin n such that for each fixed point i, either f or its rerooting at i selects i.
-/

theorem mms_basin_choice {n : ℕ} (hn : 0 < n) :
    ∃ G : (Fin n → Fin n) → Fin n,
      ∀ f i, f i = i → G f = i ∨ G (mms_reroot i f) = i := by
  classical
  let top := fun (f : Fin n → Fin n) (i : Fin n) =>
    f i = i ∧ ∀ j, f j = j → j ≠ i → (mms_basin f j).card < (mms_basin f i).card
  have opt (f : Fin n → Fin n) : ∃ i, ∀ j, top f j → i = j := by
    by_cases H : ∃ i, top f i
    · obtain ⟨i,hi⟩ := H
      refine ⟨i,fun j hj => ?_⟩
      by_contra hne
      exact (Nat.lt_asymm (hi.2 j hj.1 (Ne.symm hne)) (hj.2 i hi.1 hne))
    · exact ⟨⟨0,hn⟩,fun j hj => (H ⟨j,hj⟩).elim⟩
  choose G hg using opt
  refine ⟨G,fun f i hfix => ?_⟩
  by_cases h : top f i
  · exact Or.inl (hg f i h)
  have hf' : mms_reroot i f i = i := by simp [mms_reroot,hfix]
  have hnot : ¬ ∀ j, f j = j → j ≠ i → (mms_basin f j).card < (mms_basin f i).card :=
    fun hh => h ⟨hfix,hh⟩
  push Not at hnot
  obtain ⟨j,hj,hne,hge⟩ := hnot
  right
  apply hg _ i
  refine ⟨hf',?_⟩
  intro k hk hki
  have hlt := mms_basin_increase hf' hk hki
  rw [mms_reroot_involutive i f] at hlt
  exact lt_trans (lt_of_lt_of_le hlt hge) (mms_basin_increase hfix hj hne)
