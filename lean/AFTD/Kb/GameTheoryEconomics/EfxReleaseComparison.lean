import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxReleaseCrossedOffers
import AFTD.Kb.GameTheoryEconomics.EfxReleaseBasis
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxHallPileStart
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_release_comparison

Topic: fair_division   Node: 869856dd356a

Provenance: original. Related work: OP-7, IN-4063. From the question after experiment 103955, using minimal wanted subsets twice at the initial payments. Compare the interchangeable options in efx_terminal_pair_options and the vacancy proof in arXiv:2612.45371 §3. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md.

Fix strictly positive real additive values u for n agents and m goods, an omitted agent e, and a separate monotone real bundle score f i for every agent i, nondecreasing under inclusion. Use EfxRelease. A table is occupied if it partitions all goods, with nonempty mutually EFX bundles for all agents other than e. The test scopeTest f e X asks for at least one i other than e with f i (X i) ≤ f i (X e). The condition scopeBest f u e X means Pareto optimal payments among occupied tables satisfying this test, considering only the agents other than e. First, for every such optimum X all regular agents can afford every deletion from X e, meaning clear u e X (X e). Second, for every occupied X failing clear u e X (X e), there is a table Y satisfying scopeBest f u e Y and clear u e Y (Y e) which weakly improves every regular payment and strictly improves at least one compared with X.
-/

set_option maxHeartbeats 1600000
open Finset EfxTwin EfxDeficit EfxRelease
set_option maxHeartbeats 1500000
open Finset EfxTwin EfxRelease
namespace EfxRelease
variable {n m : ℕ} {u : Row n m} {e : Fin n} {X : Table n m}

lemma witness_move {f : Fin n → Bag m → ℝ} (mf : ∀ i, Monotone (f i))
    (hu : ∀ i g, 0 < u i g) (oc : occupied u e X) (bad : ¬clear u e X (X e)) :
    ∃ Y, occupied u e Y ∧ scopeTest f e Y ∧ gains u e X Y := by
  obtain ⟨Y,Z,h,i,_,ie,oy,oz,gy,gz,_,_,zy,yz,_⟩ :=
    efx_release_crossed_offers hu oc bad
  rcases le_total (f i (Y i)) (f i (Z i)) with le|le
  · exact ⟨Y,oy,⟨i,ie,le.trans (mf i zy)⟩,gy⟩
  exact ⟨Z,oz,⟨i,ie,le.trans (mf i yz)⟩,gz⟩

lemma above {f : Fin n → Bag m → ℝ} (oc : occupied u e X) (sx : scopeTest f e X) :
    ∃ Y, scopeBest f u e Y ∧ ∀ i, i ≠ e → val u i (X i) ≤ val u i (Y i) := by
  classical
  let W := (univ : Finset (Fin n)).erase e
  let F := univ.filter fun Y : Table n m => occupied u e Y ∧ scopeTest f e Y ∧
    ∀ i, i ≠ e → val u i (X i) ≤ val u i (Y i)
  obtain ⟨Y,hy,top⟩ := F.exists_max_image (fun Z => ∑ i ∈ W, val u i (Z i))
    ⟨X,mem_filter.mpr ⟨mem_univ _,oc,sx,fun _ _ => le_rfl⟩⟩
  obtain ⟨oy,sy,up⟩ := (mem_filter.mp hy).2
  refine ⟨Y,⟨oy,sy,?_⟩,up⟩
  intro Z oz sz gain
  obtain ⟨le,i,ie,lt⟩ := gain
  have zz : Z ∈ F := mem_filter.mpr ⟨mem_univ _,oz,sz,
    fun j je => (up j je).trans (le j je)⟩
  apply not_lt_of_ge (top Z zz)
  exact sum_lt_sum (fun j hj => le j (mem_erase.mp hj).1)
    ⟨i,mem_erase.mpr ⟨ie,mem_univ _⟩,lt⟩
end EfxRelease

theorem efx_release_comparison {n m : ℕ} {u : EfxRelease.Row n m}
    {e : Fin n} {f : Fin n → Bag m → ℝ}
    (hu : ∀ i g, 0 < u i g) (mf : ∀ i, Monotone (f i)) :
    (∀ X, scopeBest f u e X → clear u e X (X e)) ∧
    ∀ X, occupied u e X → ¬clear u e X (X e) →
      ∃ Y, scopeBest f u e Y ∧ clear u e Y (Y e) ∧ gains u e X Y := by
  have clean (X : Table n m) (op : scopeBest f u e X) : clear u e X (X e) := by
    by_contra bad
    obtain ⟨Y,oy,sy,g⟩ := witness_move mf hu op.1 bad
    exact op.2.2 Y oy sy g
  refine ⟨clean,?_⟩
  intro X oc bad
  obtain ⟨Y,oy,sy,gy⟩ := witness_move mf hu oc bad
  obtain ⟨Z,oz,le⟩ := above oy sy
  obtain ⟨lo,i,ie,lt⟩ := gy
  exact ⟨Z,oz,clean Z oz,fun j je => (lo _ je).trans (le _ je),i,ie,lt.trans_le (le _ ie)⟩
