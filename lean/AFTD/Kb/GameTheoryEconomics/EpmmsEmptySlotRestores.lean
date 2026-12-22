import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsFailureIffDoubleSplit
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.Tcs.G

/-!
# epmms_empty_slot_restores

Topic: fair_division   Node: 916c5871953d

Provenance: helper lemma. OP-3130, arXiv:2612.06515, Section 6 and Appendix A. Compare arXiv:2612.28336, Sections 3 and 4.2.

In a complete partition with an empty slot e, a voter accepts slot a if her pairwise maximin comparisons hold against all slots except possibly b, she rejects b, and a,b,e are distinct.
-/

set_option maxHeartbeats 2500000
open E3130 Finset
namespace E3130.Remain
variable {n m : ℕ}

lemma divideMiddle (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g)
    {A B C : Goods m} (ac : Disjoint A C) (bc : Disjoint B C)
    (good : ok v A C) (fail : ¬ ok v B C) :
    ∃ U ⊆ B, worth v U < worth v A ∧ worth v (B \ U) < worth v A := by
  obtain ⟨U,ub,W,wc,lo,hi⟩ := (epmms_failure_iff_double_split _ _ _ bc).mp fail
  have pos (Z) : 0 ≤ worth v Z := sum_nonneg (fun _ _ => hv _)
  have left : worth v W ≤ worth v A := by
    by_contra! h
    refine (epmms_failure_iff_double_split _ _ _ ac).mpr ?_ good
    exact ⟨A,Subset.refl _,W,wc,h,by simpa [worth,additive_valuation] using ((pos _).trans_lt hi)⟩
  have right : worth v (C \ W) ≤ worth v A := by
    by_contra! h
    refine (epmms_failure_iff_double_split _ _ _ ac).mpr ?_ good
    exact ⟨∅,empty_subset _,W,wc,by simpa [worth,additive_valuation] using ((pos _).trans_lt lo),by simpa using h⟩
  exact ⟨U,ub,lo.trans_le left,hi.trans_le right⟩
end E3130.Remain

theorem epmms_empty_slot_restores {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (i : Fin n) (hv : ∀ g, 0 ≤ u i g) (x : Fin n → Goods m) (hx : part x)
    (a b e : Fin n) (ab : a ≠ b) (ae : a ≠ e) (be : b ≠ e) (he : x e = ∅)
    (rb : ¬ takes u i (x b)) (sat : ∀ j, j ≠ b → ok (u i) (x a) (x j)) :
    takes u i (x a) := by
  classical
  obtain ⟨c,bad⟩ : ∃ c, ¬ ok (u i) (x b) (x c) := by
    by_contra! no
    exact rb ⟨x,hx,b,rfl,no⟩
  have bc : b ≠ c := by rintro rfl; exact bad (own _ hv _)
  by_cases h : ok (u i) (x a) (x b)
  · refine ⟨x,hx,a,rfl,fun j => ?_⟩
    by_cases e : j = b
    · simpa [e] using h
    exact sat j e
  have ac : a ≠ c := by
    intro eq
    subst c
    rcases le_total (worth (u i) (x b)) (worth (u i) (x a)) with le|le
    · exact h (epmms_ok_of_value _ _ _ le (hx.1 _ _ ab))
    exact bad (epmms_ok_of_value _ _ _ le (hx.1 _ _ ab.symm))
  obtain ⟨U,ub,lo,hi⟩ := E3130.Remain.divideMiddle _ hv (hx.1 _ _ ac)
    (hx.1 _ _ bc) (sat _ bc.symm) bad
  have d : Disjoint U (x b \ U) := disjoint_sdiff
  have hp := swap_part hx be (Y:=U) (Z:=x b \ U)
    (by rw [he,union_empty,union_sdiff_of_subset ub]) d
  refine ⟨_,hp,a,by simp [swapParts,ab,ae],fun j => ?_⟩
  by_cases jb : j = b
  · subst j
    simpa [swapParts] using epmms_ok_of_value _ _ _ lo.le ((hx.1 _ _ ab).mono_right ub)
  by_cases je : j = e
  · subst j
    simpa [swapParts,be.symm] using epmms_ok_of_value _ _ _ hi.le
      ((hx.1 _ _ ab).mono_right (show x b \ U ⊆ x b from sdiff_subset))
  simpa [swapParts,jb,je] using sat j jb
