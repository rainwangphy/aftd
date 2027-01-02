import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxReleasePriceBalance
import AFTD.Kb.GameTheoryEconomics.EfxReleaseTerminal
import AFTD.Kb.GameTheoryEconomics.EfxReleasePricePeak
import AFTD.Kb.GameTheoryEconomics.EfxReleaseBasis
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxHallPileStart
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_release_three_low

Topic: fair_division   Node: ec86aac3cfba

Provenance: helper lemma. OP-7, IN-4063. Experiments 103723, 103767, 103769, 103801. Compare efx_partial_replacement_barrier and efx_terminal_pair_options. Reuses the minimal wanted subset idea from arXiv:1907.04596 §2. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md.

Use EfxRelease with strictly positive real additive values u. A price peak X for omission e maximizes the occupied payments in the Pareto order among disjoint partitions with nonempty mutually EFX occupied bundles and enough value in the free pile X e for e to cover their single deletions. Suppose X is such a peak. Let D be a proper subset of X e. Each occupied row can pay for every deletion of D. Agent e can pay for every occupied deletion with D. Call a seat low if in row e it fails to pay for some deletion of an occupied seat or of D (negation of high u e X D). If two distinct occupied agents i,j strictly prefer D to their own bundles, both their seats are low and a third occupied agent different from i and j also has a low seat.
-/

set_option maxHeartbeats 1600000
open Finset EfxTwin EfxDeficit EfxRelease
open Finset EfxTwin EfxRelease

theorem efx_release_three_low {n m : ℕ} {u : EfxRelease.Row n m} {e i j : Fin n}
    {X : EfxRelease.Table n m} {D : Bag m}
    (hu : ∀ a g, 0 < u a g) (opt : peak u e X)
    (ie : i ≠ e) (je : j ≠ e) (ij : i ≠ j)
    (sub : D ⊂ X e) (cl : clear u e X D) (ce : cap u e X e D)
    (wi : val u i (X i) < val u i D) (wj : val u j (X j) < val u j D) :
    ¬high u e X D (X i) ∧ ¬high u e X D (X j) ∧
      ∃ a, a ≠ e ∧ a ≠ i ∧ a ≠ j ∧ ¬high u e X D (X a) := by
  classical
  refine ⟨fun hi => (seed hu opt ie sub.1 cl wi).1
    (high_raise hi (monotone hu e subset_union_right)),
    fun hj => (seed hu opt je sub.1 cl wj).1
    (high_raise hj (monotone hu e subset_union_right)),?_⟩
  by_contra no
  obtain ⟨a,ae,aj,al,ab⟩ := (efx_release_price_balance hu opt je sub cl ce wj).1
  obtain ⟨S,ne,lo,lt⟩ := (efx_release_price_balance hu opt ie sub cl ce wi).2
  have ai : a = i := by
    by_contra na
    exact no ⟨a,ae,na,aj,al⟩
  subst a
  have only (b) (bs : b ∈ S) : b = j := by
    obtain ⟨be,bi,bl⟩ := lo b bs
    by_contra nb
    exact no ⟨b,be,bi,nb,bl⟩
  obtain ⟨b,bs⟩ := ne
  have js : j ∈ S := (only b bs) ▸ bs
  have eq : S = {j} := by
    ext c
    rw [mem_singleton]
    exact ⟨only c,fun h => h.symm ▸ js⟩
  rw [eq,sum_singleton,sum_singleton] at lt
  have dis : Disjoint (X e \ D) (X j) :=
    (opt.1.1.1 e j je.symm).mono_left sdiff_subset
  have sum : val u i ((X e \ D) ∪ X j) = val u i (X e \ D) + val u i (X j) :=
    sum_union dis
  exact lt.not_ge ((ab.trans_eq sum).le)
