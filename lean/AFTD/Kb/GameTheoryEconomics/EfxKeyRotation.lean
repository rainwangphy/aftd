import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxResidualFloor
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_key_rotation

Topic: fair_division   Node: 4d7b1eae81f7

Provenance: helper lemma. OP-7, IN-4034. Use step 10, efx_orderly_stock_improvement and the two-spare analysis after efx_priority_two_mixed_offers and efx_five_two_spares_safe_transfer_barrier. Compare arXiv:2102.10654 Sections 3 to 5 on discarded parts and cycles, and the charity result at https://rainwangphy.github.io/aftd-platform/blog/2026-12-31-op-7-3/. See state/campaigns/efx_additive_exists_of_five_le/walk.md and experiment 103347.

Suppose old bundles in a nonnegative additive market consist of one distinct key good K and an additional stock L per agent, with disjoint bundles, every stock affordable at the old payments by every agent, and at least floor(n/2) disjoint spare goods each individually affordable by everyone. Let a permutation give each agent one of her favorite keys, strictly better than her old key. Its value to her does not exceed her old payment but together with any spare strictly exceeds it. Then some partial EFX allocation makes all agents strictly better off.
-/

set_option maxHeartbeats 1400000
open Finset EfxTwin

theorem efx_key_rotation {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (L : Fin n → Bag m) (K : Fin n → Fin m) (U : Bag m) (p : Equiv.Perm (Fin n))
    (hu : ∀ i g, 0 ≤ u i g)
    (dis : is_partial_allocation (fun i => insert (K i) (L i))) (sep : ∀ i, K i ∉ L i)
    (free : ∀ i, Disjoint U (insert (K i) (L i)))
    (size : n / 2 ≤ U.card)
    (cap : ∀ i j, EfxTwin.V (u i) (L j) ≤ EfxTwin.V (u i) (insert (K i) (L i)))
    (low : ∀ i, ∀ g ∈ U, u i g ≤ EfxTwin.V (u i) (insert (K i) (L i)))
    (fav : ∀ i j, u i (K j) ≤ u i (K (p i)))
    (better : ∀ i, u i (K i) < u i (K (p i)))
    (base : ∀ i, u i (K (p i)) ≤ EfxTwin.V (u i) (insert (K i) (L i)))
    (big : ∀ i, ∀ g ∈ U, EfxTwin.V (u i) (insert (K i) (L i)) < u i (K (p i)) + u i g) :
    ∃ X : Fin n → Bag m, is_partial_allocation X ∧
      (∀ i, EfxTwin.V (u i) (insert (K i) (L i)) < EfxTwin.V (u i) (X i)) ∧
      (∀ i j, i ≠ j → Pass (u i) (X i) (X j)) := by
  classical
  have value (i : Fin n) {x : Fin m} {T : Bag m} (hx : x ∉ T) :
      EfxTwin.V (u i) (insert x T) = u i x + EfxTwin.V (u i) T := sum_insert hx
  let c i := EfxTwin.V (u i) (insert (K i) (L i)) - u i (K (p i))
  have nn (i) : 0 ≤ c i := sub_nonneg.mpr (base i)
  have own (i) : c i < EfxTwin.V (u i) (L i) := by
    unfold c
    rw [sub_lt_iff_lt_add',value i (sep i)]
    exact add_lt_add_left (better i) _
  have high (i) (x) (hx : x ∈ U) : c i < u i x :=
    sub_lt_iff_lt_add'.mpr (big i x hx)
  have dl : is_partial_allocation L :=
    fun i j ne => (dis i j ne).mono (subset_insert _ _) (subset_insert _ _)
  obtain ⟨Y,dy,above,pass,form⟩ := efx_residual_floor u L c U univ nn (fun i _ => own i) dl
    (fun i => (free i).mono_right (subset_insert _ _)) (by simp; omega) high
  have apart (i j) : K i ∉ Y j := by
    rcases form j with ⟨a,sub⟩|⟨x,xu,eq⟩
    · by_cases ia : i = a
      · subst a
        exact fun h => sep i (sub h)
      exact fun h => disjoint_left.mp (dis i a ia) (mem_insert_self _ _)
        (mem_insert_of_mem (sub h))
    intro e
    rw [eq,mem_singleton] at e
    exact disjoint_left.mp (free i) xu (mem_insert.mpr (.inl e.symm))
  have bound (i j) : EfxTwin.V (u i) (Y j) ≤ EfxTwin.V (u i) (insert (K i) (L i)) := by
    rcases form j with ⟨a,sub⟩|⟨x,xu,eq⟩
    · refine le_trans ?_ (cap i a)
      exact sum_le_sum_of_subset_of_nonneg sub (fun y _ _ => hu i y)
    rw [eq]
    simpa only [EfxTwin.V,additive_valuation,sum_singleton] using low i x xu
  have gain (i) : EfxTwin.V (u i) (insert (K i) (L i)) <
      EfxTwin.V (u i) (insert (K (p i)) (Y i)) := by
    rw [value i (apart (p i) i)]
    exact sub_lt_iff_lt_add'.mp (above i)
  refine ⟨fun i => insert (K (p i)) (Y i),?_,gain,?_⟩
  · intro i j ne
    refine disjoint_insert_left.mpr ⟨?_,disjoint_insert_right.mpr ⟨apart _ _,dy _ _ ne⟩⟩
    intro h
    have e := (mem_insert.mp h).resolve_right (apart (p i) j)
    exact disjoint_left.mp (dis _ _ (p.injective.ne ne)) (mem_insert_self _ _)
      (mem_insert.mpr (.inl e))
  intro i j ne x hx
  rcases mem_insert.mp hx with rfl|h
  · rw [erase_insert (apart (p j) j)]
    exact (bound i j).trans (gain i).le
  have diff : K (p j) ≠ x := fun e => apart (p j) j (e.symm ▸ h)
  have still : K (p j) ∉ (Y j).erase x := fun t => apart (p j) j (mem_of_mem_erase t)
  rw [erase_insert_of_ne diff,value i still,value i (apart (p i) i)]
  exact add_le_add (fav i (p j)) (pass i j ne x h)
