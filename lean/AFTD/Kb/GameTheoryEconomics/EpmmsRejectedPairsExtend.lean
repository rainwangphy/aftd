import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsPairSplitDominates
import AFTD.Kb.GameTheoryEconomics.EpmmsFailureIffDoubleSplit
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue

/-!
# epmms_rejected_pairs_extend

Topic: fair_division   Node: cde0e21fdcfc

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

In an indexed partition, a bundle satisfactory toward all unfrozen parts is satisfactory toward every frozen part as well when each frozen part has size at most two and is rejected by that agent.
-/

set_option maxHeartbeats 2000000
open E3130 Finset

theorem epmms_rejected_pairs_extend {m n : ℕ} (u : Fin n → Fin m → ℝ)
    (i : Fin n) (hv : ∀ j, 0 ≤ u i j)
    (y : Fin n → Goods m) (hy : part y)
    (a : Fin n) (ha : ∀ j, ¬ ok (u i) (y a) (y j) →
      (y j).card ≤ 2 ∧ ¬ takes u i (y j)) :
    takes u i (y a) := by
  classical
  by_cases all : ∀ j, ok (u i) (y a) (y j)
  · exact ⟨y,hy,a,rfl,all⟩
  push Not at all
  obtain ⟨b,hb⟩ := all
  let B := univ.filter fun j => ¬ ok (u i) (y a) (y j)
  obtain ⟨c,hc,top⟩ := exists_max_image B (fun j => worth (u i) (y j))
    ⟨b,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  have fail := (mem_filter.mp hc).2
  have ac : a ≠ c := by rintro rfl; exact fail (own _ hv _)
  obtain ⟨small,reject⟩ := ha c fail
  have dom := epmms_pair_split_dominates _ hv _ _ small (hy.1 _ _ ac) fail
  exfalso
  apply reject
  refine ⟨y,hy,c,rfl,?_⟩
  intro j
  by_cases cj : c=j
  · subst j; exact own _ hv _
  by_cases low : worth (u i) (y j) ≤ worth (u i) (y c)
  · exact epmms_ok_of_value _ _ _ low (hy.1 _ _ cj)
  have aj : a ≠ j := by
    rintro rfl
    exact fail (epmms_ok_of_value _ _ _ (le_of_not_ge low) (hy.1 _ _ ac))
  by_contra h
  obtain ⟨W,hw,T,ht,e,f⟩ := (epmms_failure_iff_double_split _ _ _ (hy.1 _ _ cj)).mp h
  obtain ⟨V,hv',g,k⟩ := dom W hw
  have h' := (epmms_failure_iff_double_split (u i) _ _ (hy.1 _ _ aj)).mpr
    ⟨V,hv',T,ht,g.trans_lt e,k.trans_lt f⟩
  exact low (top j (mem_filter.mpr ⟨mem_univ _,h'⟩))
