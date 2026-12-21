import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsRejectedPairsExtend
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsFailureIffDoubleSplit
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsPairSplitDominates

/-!
# epmms_obstructing_triple

Topic: fair_division   Node: 59851b8c79f5

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

Suppose a voter rejects a part A in a partition and rejects every part toward which A fails pairwise satisfaction. A most valuable such part B has at least three goods. It in turn fails toward some C which does not cause a failure for A. The three parts have strictly increasing values.
-/

set_option maxHeartbeats 2000000
open E3130 Finset
namespace E3130
def barrier {m : ℕ} (v : Fin m → ℝ) (A B C : Goods m) :=
  Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ 3 ≤ B.card ∧
  worth v A < worth v B ∧ worth v B < worth v C ∧
  ¬ ok v A B ∧ ¬ ok v B C ∧ ok v A C
end E3130

theorem epmms_obstructing_triple {m n : ℕ} (u : Fin n → Fin m → ℝ)
    (i : Fin n) (hv : ∀ g, 0 ≤ u i g) (y : Fin n → Goods m) (hy : part y)
    (a : Fin n) (ra : ¬ takes u i (y a))
    (hr : ∀ j, ¬ ok (u i) (y a) (y j) → ¬ takes u i (y j)) :
    ∃ b c, barrier (u i) (y a) (y b) (y c) := by
  classical
  have bad (j) (r : ¬ takes u i (y j)) : ∃ k, ¬ ok (u i) (y j) (y k) := by
    by_contra! sat
    exact r ⟨y,hy,j,rfl,sat⟩
  have lt (j k) (h : ¬ ok (u i) (y j) (y k)) :
      j ≠ k ∧ worth (u i) (y j) < worth (u i) (y k) := by
    have ne : j ≠ k := by rintro rfl; exact h (own _ hv _)
    exact ⟨ne,lt_of_not_ge fun le => h (epmms_ok_of_value _ _ _ le (hy.1 _ _ ne))⟩
  obtain ⟨j,hj⟩ := bad _ ra
  let D := univ.filter fun k => ¬ ok (u i) (y a) (y k)
  obtain ⟨b,hb,mx⟩ := exists_max_image D (fun k => worth (u i) (y k))
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have ab := (mem_filter.mp hb).2
  obtain ⟨c,bc⟩ := bad _ (hr b ab)
  obtain ⟨nab,lab⟩ := lt _ _ ab
  obtain ⟨nbc,lbc⟩ := lt _ _ bc
  have nac : a ≠ c := by rintro rfl; exact lab.not_ge lbc.le
  have ac : ok (u i) (y a) (y c) := by
    by_contra h
    exact lbc.not_ge (mx c (mem_filter.mpr ⟨mem_univ _,h⟩))
  refine ⟨b,c,hy.1 _ _ nab,hy.1 _ _ nac,hy.1 _ _ nbc,?_,lab,lbc,ab,bc,ac⟩
  by_contra! sm
  obtain ⟨W,hw,T,ht,e,f⟩ := (epmms_failure_iff_double_split _ _ _ (hy.1 _ _ nbc)).mp bc
  obtain ⟨V,hv',g,k⟩ := epmms_pair_split_dominates _ hv _ _ (by omega) (hy.1 _ _ nab) ab W hw
  exact ((epmms_failure_iff_double_split _ _ _ (hy.1 _ _ nac)).mpr
    ⟨V,hv',T,ht,g.trans_lt e,k.trans_lt f⟩) ac
