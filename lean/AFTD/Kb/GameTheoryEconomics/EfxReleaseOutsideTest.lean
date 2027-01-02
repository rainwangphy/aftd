import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxReleaseComparisonExists
import AFTD.Kb.GameTheoryEconomics.EfxReleaseComparison
import AFTD.Kb.GameTheoryEconomics.EfxReleaseCrossedOffers
import AFTD.Kb.GameTheoryEconomics.EfxReleaseBasis
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxHallPileStart
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxReleaseSingleton
import AFTD.Kb.GameTheoryEconomics.EfxSpareOffers
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# efx_release_outside_test

Topic: fair_division   Node: 52eb95488199

Provenance: original. Related work: OP-7, IN-4063. From the question after experiment 103955, using minimal wanted subsets twice at the initial payments. Compare the interchangeable options in efx_terminal_pair_options and the vacancy proof in arXiv:2612.45371 §3. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md.

Fix positive real additive u, an agent e and a table X satisfying EfxRelease.scopeBest (val u) u e X. Use own utility in the score test. The following three conclusions hold. At least one h different from e weakly prefers X e to X h. For every h different from e who strictly prefers X e to X h, each j other than h and e strictly prefers X j to X h. Finally, for any h other than e who weakly prefers X e to X h, suppose e values every one-item deletion of every X j with j different from e and h at most as highly as her better bundle among X h and X e. Then there exists a complete EFX assignment, that is, ∃ σ, is_efx_goods u σ.
-/

set_option maxHeartbeats 1600000
open Finset EfxTwin EfxDeficit EfxRelease
set_option maxHeartbeats 1500000
open Finset EfxTwin EfxRelease
namespace EfxRelease
variable {n m : ℕ} {u : Row n m} {e : Fin n} {X : Table n m}

lemma no_repeat (hu : ∀ i g, 0 < u i g) (opt : scopeBest (val u) u e X)
    (h : Fin n) (he : h ≠ e) (win : val u h (X h) < val u h (X e)) :
    ∀ j, j ≠ e → j ≠ h → val u j (X h) < val u j (X j) := by
  have cl := (efx_release_comparison hu (fun i => fun _ _ sub => EfxRelease.monotone hu i sub)).1 X opt
  obtain ⟨Y,oy,inc,yh,ye,same,_⟩ := releaseTake opt.1 hu (Subset.refl _) cl he win
  intro j je jh
  by_contra! le
  refine opt.2.2 Y oy ?_ inc
  exact ⟨j,je,by simpa [ye,same j je jh] using le⟩
lemma table_finish {n m : ℕ} {u : Row n m} {X : Table n m}
    (hu : ∀ i g, 0 < u i g) (all : allGoods X)
    (fair : ∀ i j, i ≠ j → Pass (u i) (X i) (X j)) :
    ∃ σ, is_efx_goods u σ := by
  obtain ⟨σ,hσ,_⟩ := efx_spare_offers u (fun i g => (hu i g).le) X ∅ all.1 fair
    (by simp) (fun g => Or.inr (all.2 g))
    (fun g hg => (notMem_empty g hg).elim)
  exact ⟨σ,hσ⟩

lemma direct_finish {n m : ℕ} {u : Row n m} {e : Fin n} {X : Table n m}
    (hu : ∀ i g, 0 < u i g) (oc : occupied u e X)
    (ce : cap u e X e (X e)) (c : clear u e X (X e)) :
    ∃ σ, is_efx_goods u σ := by
  refine table_finish hu oc.1 ?_
  intro i j ij
  by_cases ie : i = e
  · subst i
    exact ce j ij.symm
  by_cases je : j = e
  · subst j
    exact c i ie
  exact oc.2.2 i ie j je

lemma choose_seat (hu : ∀ i g, 0 < u i g) (oc : occupied u e X)
    (cl : clear u e X (X e)) (h : Fin n) (he : h ≠ e)
    (ok : val u h (X h) ≤ val u h (X e))
    (top : ∀ j, j ≠ e → j ≠ h → ∀ g ∈ X j,
        val u e ((X j).erase g) ≤ max (val u e (X h)) (val u e (X e))) :
    ∃ σ, is_efx_goods u σ := by
  rcases le_total (val u e (X h)) (val u e (X e)) with le|le
  · refine direct_finish hu oc ?_ cl
    intro j je g gj
    by_cases jh : j = h
    · subst j; exact (monotone hu e (erase_subset _ _)).trans le
    exact (top j je jh g gj).trans (max_le le le_rfl)
  let q := Equiv.swap e h
  have qe : q e = h := Equiv.swap_apply_left _ _
  have qh : q h = e := Equiv.swap_apply_right _ _
  apply table_finish hu (relabel oc.1 q)
  intro i j ij
  change Pass (u i) (X (q i)) (X (q j))
  by_cases ie : i = e
  · subst i
    rw [qe]
    intro g gj
    by_cases je : q j = e
    · rw [je] at gj ⊢
      exact (monotone hu e (erase_subset _ _)).trans le
    have jh : q j ≠ h := fun eq => ij (q.injective (qe.trans eq.symm))
    exact (top _ je jh g gj).trans (max_le le_rfl le)
  have hi : val u i (X i) ≤ val u i (X (q i)) := by
    by_cases ih : i = h
    · subst i;rw [qh];exact ok
    rw [show q i = i from Equiv.swap_apply_of_ne_of_ne ie ih]
  intro g gj
  refine le_trans ?_ hi
  by_cases je : q j = e
  · rw [je] at gj ⊢
    exact cl i ie g gj
  exact oc.2.2 _ ie _ je g gj
end EfxRelease

theorem efx_release_outside_test {n m : ℕ} {u : EfxRelease.Row n m}
    {e : Fin n} {X : EfxRelease.Table n m}
    (hu : ∀ i g, 0 < u i g) (opt : scopeBest (val u) u e X) :
    (∃ h, h ≠ e ∧ val u h (X h) ≤ val u h (X e)) ∧
    (∀ h, h ≠ e → val u h (X h) < val u h (X e) →
      ∀ j, j ≠ e → j ≠ h → val u j (X h) < val u j (X j)) ∧
    ∀ h, h ≠ e → val u h (X h) ≤ val u h (X e) →
      (∀ j, j ≠ e → j ≠ h → ∀ g ∈ X j,
        val u e ((X j).erase g) ≤ max (val u e (X h)) (val u e (X e))) →
      ∃ σ, is_efx_goods u σ := by
  have cl := (efx_release_comparison hu (fun i => fun _ _ sub => EfxRelease.monotone hu i sub)).1 X opt
  exact ⟨opt.2.1,no_repeat hu opt,choose_seat hu opt.1 cl⟩
