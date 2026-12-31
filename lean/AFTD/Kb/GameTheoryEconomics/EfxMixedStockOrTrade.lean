import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxCyclicFragmentTrade
import AFTD.Kb.GameTheoryEconomics.EfxCyclicOfferDecomposition

/-!
# efx_mixed_stock_or_trade

Topic: fair_division   Node: e7dc33f37240

Provenance: helper lemma. OP-7, IN-3667, line 3. The obstruction left by efx_orderly_stock_improvement. Compare arXiv:2102.10654, Sections 3–4.

Given EfxRot.Parts and thresholds defined by any table Y, suppose j strictly wants core j with stock j at her threshold. Then either a recipient can win a subset of her own core with stock j, with every deletion covered at the thresholds, or the bare cores admit a nonempty trade fixing everyone except demanders of stock j with their own cores. A trade uses only goods of the cores, with disjoint bundles, and every changed agent strictly gains over her own bare core.
-/

open scoped Classical
open Finset EfxReach EfxPriorityPool EfxRot
set_option maxHeartbeats 1600000

theorem efx_mixed_stock_or_trade {n m : ℕ} {u : Fin n → Fin m → ℝ}
    {X C L Y : Table n m} (P : Parts u X C L)
    {j : Fin n} (low : win u Y j (C j ∪ L j)) :
    (∃ i, ∃ A ⊆ C i ∪ L j, gets u Y i A) ∨
    trades u C (univ.filter fun i => win u Y i (C i ∪ L j)) := by
  classical
  by_cases ok : ∃ i, ∃ A ⊆ C i ∪ L j, gets u Y i A
  · exact Or.inl ok
  right
  let W := (L j).powerset.filter fun T => ∃ i, win u Y i (C i ∪ T)
  have ne : W.Nonempty := ⟨L j,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),j,low⟩⟩
  obtain ⟨T,ht,mn⟩ := W.exists_min_image card ne
  obtain ⟨sub',a,ha⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp sub'
  let D := univ.filter fun i => win u Y i (C i ∪ T)

  have inc (i) (hi : i ∈ D) : i ∈ univ.filter (fun k => win u Y k (C k ∪ L j)) :=
    mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2
      (EfxRot.mono P.pos i (union_subset_union (Subset.refl _) sub))⟩
  have frag (i) (hi : i ∈ D) : ∃ A ⊆ C i, (¬win u Y i (A ∪ T)) ∧
      ∃ k ∈ D, win u Y k (A ∪ T) := by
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

    have kd : k ∈ D := mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le gain.2
      ((EfxRot.mono P.pos _ sB).trans (fav k sub))⟩
    have tb : T ⊆ B := by
      intro g hg
      by_contra ng
      have le : B ⊆ C i ∪ T.erase g := by
        intro x hx
        exact (mem_union.mp (sB hx)).elim (fun h => mem_union_left _ h)
          (fun h => mem_union_right _ (mem_erase.mpr ⟨fun e => ng (e ▸ hx),h⟩))
      have st : T.erase g ⊆ L j := (erase_subset _ _).trans sub
      have smaller := mn (T.erase g) (mem_filter.mpr ⟨mem_powerset.mpr st,
        k,lt_of_lt_of_le gain.2 ((EfxRot.mono P.pos k le).trans (fav k st))⟩)
      rw [card_erase_of_mem hg] at smaller
      have := card_pos.mpr (show T.Nonempty from ⟨g,hg⟩)
      omega
    refine ⟨B \ T,?_,?_⟩
    · intro g hg
      exact (mem_union.mp (sB (mem_sdiff.mp hg).1)).resolve_right (mem_sdiff.mp hg).2
    rw [sdiff_union_of_subset tb]
    exact ⟨fun w => ok ⟨i,B,sB.trans sc,gain.1,w⟩,k,kd,gain.2⟩
  choose! A subA no getsA using frag
  have wanted (i) (hi : i ∈ D) : ∃ k ∈ D,
      EfxPriorityPool.val u k (A k) < EfxPriorityPool.val u k (A i) := by
    obtain ⟨k,hk,w⟩ := getsA i hi
    have lt := lt_of_le_of_lt (le_of_not_gt (no k hk)) w
    have eq (r) (hr : r ∈ D) : EfxPriorityPool.val u k (A r ∪ T) =
        EfxPriorityPool.val u k (A r) + EfxPriorityPool.val u k T :=
      sum_union ((P.cross _ _).mono (subA _ hr) sub)
    rw [eq k hk,eq i hi] at lt
    exact ⟨k,hk,lt_of_add_lt_add_right lt⟩
  obtain ⟨V,hv,subV,chg,better,fixed⟩ :=
    efx_cyclic_fragment_trade P.cores (show D.Nonempty from ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩)
      A subA wanted
  exact ⟨V,hv,subV,chg,better,fun i hi => fixed i (mt (inc i) hi)⟩
