import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxResidualFloor
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_prefix_rotation

Topic: fair_division   Node: 63057418f871

Provenance: original. Related work: OP-7, IN-4034. Use step 10, efx_orderly_stock_improvement and the two-spare analysis after efx_priority_two_mixed_offers and efx_five_two_spares_safe_transfer_barrier. Compare arXiv:2102.10654 Sections 3 to 5 on discarded parts and cycles, and the charity result at https://rainwangphy.github.io/aftd-platform/blog/2026-12-31-op-7-3/. See state/campaigns/efx_additive_exists_of_five_le/walk.md and experiment 103347.

Take n agents with nonnegative additive real values on m goods. There are two families P and L of n bundles each and a spare set U, all pairwise disjoint. Let c be nonnegative numbers indexed by agents. Each agent i values P i at least as much as every P j. Each values every single spare strictly above c i. Let W be a subset of the agents who value L i strictly above c i in their own row. Suppose the number of spares plus the ceiling of half the size of W reaches n. For every i distinct from j and x in P j let D be P j minus x. Require that i values D plus any one spare at most at the value of P i plus c i. Also for every stock L k, require i to value D plus all the goods y in that stock for which the value to i of D plus y strictly exceeds the value of P i, at most at the value of P i plus c i. Then there exists a partial allocation of disjoint bundles X containing P i at agent i, paying each i strictly more than the value of P i plus c i, and with every agent valuing her own bundle at least as much as the result of removing any one good from any rival bundle.
-/

set_option maxHeartbeats 1400000
open Finset EfxTwin

theorem efx_prefix_rotation {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (P L : Fin n → Bag m) (c : Fin n → ℝ) (U : Bag m) (W : Finset (Fin n))
    (hu : ∀ i g, 0 ≤ u i g) (nn : ∀ i, 0 ≤ c i)
    (dp : is_partial_allocation P) (dl : is_partial_allocation L)
    (cross : ∀ i j, Disjoint (P i) (L j))
    (fp : ∀ i, Disjoint U (P i)) (fl : ∀ i, Disjoint U (L i))
    (size : n ≤ (W.card+1)/2 + U.card)
    (own : ∀ i ∈ W, c i < EfxTwin.V (u i) (L i))
    (high : ∀ i, ∀ g ∈ U, c i < u i g)
    (fav : ∀ i j, EfxTwin.V (u i) (P j) ≤ EfxTwin.V (u i) (P i))
    (safe : ∀ i j, i ≠ j → ∀ x ∈ P j, ∀ g ∈ U,
      EfxTwin.V (u i) ((P j).erase x) + u i g ≤ EfxTwin.V (u i) (P i) + c i)
    (trim : ∀ i j, i ≠ j → ∀ x ∈ P j, ∀ k,
      EfxTwin.V (u i) ((P j).erase x) +
        EfxTwin.V (u i) ((L k).filter fun y =>
          EfxTwin.V (u i) (P i) < EfxTwin.V (u i) ((P j).erase x) + u i y) ≤
        EfxTwin.V (u i) (P i) + c i) :
    ∃ X : Fin n → Bag m, is_partial_allocation X ∧
      (∀ i, P i ⊆ X i) ∧
      (∀ i, EfxTwin.V (u i) (P i) + c i < EfxTwin.V (u i) (X i)) ∧
      (∀ i j, i ≠ j → Pass (u i) (X i) (X j)) := by
  classical
  obtain ⟨Y,dy,gain,test,form⟩ := efx_residual_floor u L c U W nn own dl fl size high
  have apart (i j) : Disjoint (P i) (Y j) := by
    rcases form j with ⟨k,sub⟩|⟨g,hg,eq⟩
    · exact (cross i k).mono_right sub
    rw [eq]
    exact (fp i).symm.mono_right (singleton_subset_iff.mpr hg)
  have val (i) {A B : Bag m} (ab : Disjoint A B) :
      EfxTwin.V (u i) (A ∪ B) = EfxTwin.V (u i) A + EfxTwin.V (u i) B := sum_union ab
  refine ⟨fun i => P i ∪ Y i,?_,fun _ => subset_union_left,?_,?_⟩
  · intro i j ne
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨dp i j ne,apart i j⟩,
       disjoint_union_right.mpr ⟨(apart j i).symm,dy i j ne⟩⟩
  · intro i
    rw [val i (apart i i)]
    exact add_lt_add_right (gain i) _
  intro i j ne x hx
  rw [val i (apart i i),erase_union_distrib]
  rcases mem_union.mp hx with a|b
  · rw [erase_eq_of_notMem (disjoint_left.mp (apart j j) a),
      val i ((apart j j).mono_left (erase_subset _ _))]
    by_cases some : ∃ y ∈ Y j,
        EfxTwin.V (u i) ((P j).erase x) + u i y ≤ EfxTwin.V (u i) (P i)
    · obtain ⟨y,yj,small⟩ := some
      have add : EfxTwin.V (u i) (Y j) = u i y + EfxTwin.V (u i) ((Y j).erase y) :=
        (add_sum_erase _ _ yj).symm
      rw [add,← add_assoc]
      exact add_le_add small (test i j ne y yj)
    refine le_trans ?_ (add_le_add le_rfl (gain i).le)
    rcases form j with ⟨k,sub⟩|⟨g,hg,eq⟩
    · refine le_trans (add_le_add le_rfl ?_) (trim i j ne x a k)
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => hu i y)
      intro y yj
      exact mem_filter.mpr ⟨sub yj,lt_of_not_ge (fun bad => some ⟨y,yj,bad⟩)⟩
    rw [eq]
    simpa only [EfxTwin.V,additive_valuation,sum_singleton] using safe i j ne x a g hg
  rw [erase_eq_of_notMem (disjoint_left.mp (apart j j).symm b),
    val i ((apart j j).mono_right (erase_subset _ _))]
  exact add_le_add (fav i j) (test i j ne x b)
