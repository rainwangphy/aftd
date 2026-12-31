import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxRainbowForcedOrder
import AFTD.Kb.GameTheoryEconomics.EfxCyclicOfferDecomposition

/-!
# efx_mixed_stock_sink

Topic: fair_division   Node: e08b855eaf8e

Provenance: helper lemma. OP-7, IN-3667, line 3. Partial EFX improvements at increased deletion thresholds. Compare arXiv:2102.10654, Sections 3–4, and efx_five_two_spares_safe_transfer_barrier.

For an acyclic stock whose owner still wants her core with this stock, some agent can take a subset of her own core and this stock, strictly improving at the raised thresholds and passing every deletion test at those thresholds.
-/

-- For stock j a potential objection i → k concerns deleting from i's core.
-- Every nonempty induced graph having a sink expresses acyclicity.
namespace EfxRot
open Finset EfxReach EfxPriorityPool
variable {n m : ℕ}
def orderly (u : Fin n → Fin m → ℝ) (X C L : Table n m) (j : Fin n) : Prop :=
  ∀ D : Finset (Fin n), D.Nonempty → ∃ i ∈ D, ∀ k ∈ D, k ≠ i →
    ∀ g ∈ C i, val u k ((C i ∪ L j).erase g) ≤ own u X k
end EfxRot
open Finset EfxReach EfxPriorityPool EfxRot
set_option maxHeartbeats 1200000

theorem efx_mixed_stock_sink {n m : ℕ} {u : Fin n → Fin m → ℝ}
    {X C L Y : Table n m} (P : Parts u X C L)
    (rise : ∀ i, own u X i ≤ own u Y i)
    {j : Fin n} (ok : orderly u X C L j) (low : win u Y j (C j ∪ L j)) :
    ∃ i, ∃ A ⊆ C i ∪ L j, gets u Y i A := by
  classical
  let W := (L j).powerset.filter fun T => ∃ i, win u Y i (C i ∪ T)
  have ne : W.Nonempty := ⟨L j,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),j,low⟩⟩
  obtain ⟨T,ht,mn⟩ := W.exists_min_image card ne
  obtain ⟨sub',a,ha⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp sub'
  let D := univ.filter fun i => win u Y i (C i ∪ T)
  obtain ⟨i,hi,sink⟩ := ok D ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  have fav (k) {S} (ss : S ⊆ L j) :
      val u k (C i ∪ S) ≤ val u k (C k ∪ S) := by
    have l : val u k (C i ∪ S) = val u k (C i) + val u k S :=
      sum_union ((P.cross _ _).mono_right ss)
    have r : val u k (C k ∪ S) = val u k (C k) + val u k S :=
      sum_union ((P.cross _ _).mono_right ss)
    rw [l,r]
    exact add_le_add (P.fav k i) le_rfl
  have sc : C i ∪ T ⊆ C i ∪ L j := union_subset_union (Subset.refl _) sub
  have yes : win u Y i (C i ∪ T) := (mem_filter.mp hi).2
  obtain ⟨B,sB,k,gain⟩ := shrink u Y yes
  by_cases ki : k = i
  · subst k;exact ⟨i,B,sB.trans sc,gain⟩
  by_cases back : C i ∪ T ⊆ B
  · have eq := Subset.antisymm sB back
    rw [eq] at gain
    exact ⟨i,_,sc,gain.1,yes⟩
  obtain ⟨g,hg,no⟩ := not_subset.mp back
  have be : B ⊆ (C i ∪ T).erase g := fun x hx =>
    mem_erase.mpr ⟨fun e => no (e ▸ hx),sB hx⟩
  have bad : own u Y k < val u k ((C i ∪ T).erase g) :=
    lt_of_lt_of_le gain.2 (EfxRot.mono P.pos _ be)
  exfalso
  have kw : win u Y k (C i ∪ T) := lt_of_lt_of_le bad
    (EfxRot.mono P.pos _ (erase_subset _ _))
  have kd : k ∈ D := mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le kw (fav k sub)⟩
  rcases mem_union.mp hg with gc|gt
  · exact (not_lt_of_ge ((EfxRot.mono P.pos k (erase_subset_erase g sc)).trans
      ((sink k kd ki g gc).trans (rise k)))) bad
  have le : (C i ∪ T).erase g ⊆ C i ∪ T.erase g := by
    intro x hx
    obtain ⟨xg,xm⟩ := mem_erase.mp hx
    exact (mem_union.mp xm).elim (fun h => mem_union_left _ h)
      (fun h => mem_union_right _ (mem_erase.mpr ⟨xg,h⟩))
  have st : T.erase g ⊆ L j := (erase_subset _ _).trans sub
  have smaller := mn (T.erase g) (mem_filter.mpr ⟨mem_powerset.mpr st,
    k,lt_of_lt_of_le bad ((EfxRot.mono P.pos k le).trans (fav k st))⟩)
  rw [card_erase_of_mem gt] at smaller
  have := card_pos.mpr (show T.Nonempty from ⟨g,gt⟩)
  omega
