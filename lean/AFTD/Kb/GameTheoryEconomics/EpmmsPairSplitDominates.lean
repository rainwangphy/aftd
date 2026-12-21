import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsFailureIffDoubleSplit

/-!
# epmms_pair_split_dominates

Topic: fair_division   Node: cf16cc4a7dba

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

If a bundle fails the exact pairwise maximin condition toward a disjoint pair, every split of the pair weakly dominates some split of the bundle.
-/

open E3130 Finset

theorem epmms_pair_split_dominates {m : ℕ} (v : Fin m → ℝ) (hv : ∀ j, 0 ≤ v j)
    (A B : Goods m) (h : B.card ≤ 2) (hd : Disjoint A B) (hn : ¬ ok v A B) :
    ∀ W ⊆ B, ∃ V ⊆ A, worth v V ≤ worth v W ∧ worth v (A \ V) ≤ worth v (B \ W) := by
  obtain ⟨V,va,T,tb,e,f⟩ := (epmms_failure_iff_double_split v A B hd).mp hn
  have tot : worth v A ≤ worth v B := le_of_not_ge (fun g => hn (epmms_ok_of_value _ _ _ g hd))
  have pos {S : Goods m} : 0 ≤ worth v S := sum_nonneg fun j _ => hv j
  have tpos : 0 < T.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (by
    intro k; rw [k] at e; exact (show worth v V < 0 by simpa [worth,additive_valuation] using e).not_ge pos))
  have bpos : 0 < (B \ T).card := card_pos.mpr (nonempty_iff_ne_empty.mpr (by
    intro k; rw [k] at f; exact (show worth v (A \ V) < 0 by simpa [worth,additive_valuation] using f).not_ge pos))
  intro W wb
  by_cases z : W = ∅
  · subst W; exact ⟨∅,empty_subset _,le_rfl,by simpa⟩
  by_cases z' : W=B
  · subst W; exact ⟨A,Subset.refl _,tot,by simp⟩
  have wpos := card_pos.mpr (nonempty_iff_ne_empty.mpr z)
  have wlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨wb,z'⟩)
  have add := card_sdiff_add_card_eq_card tb
  obtain ⟨a,ea⟩ := card_eq_one.mp (show W.card=1 by omega)
  have ab := wb (show a ∈ W by simp [ea])
  by_cases at' : a ∈ T
  · have eq : W = T := eq_of_subset_of_card_le (by rw [ea];exact singleton_subset_iff.mpr at') (by omega)
    rw [eq]
    exact ⟨V,va,e.le,f.le⟩
  have eq : W = B \ T := eq_of_subset_of_card_le (by
    rw [ea];exact singleton_subset_iff.mpr (mem_sdiff.mpr ⟨ab,at'⟩)) (by omega)
  rw [eq]
  exact ⟨A \ V,sdiff_subset,f.le,by rw [Finset.sdiff_sdiff_eq_self tb,Finset.sdiff_sdiff_eq_self va];exact e.le⟩
