import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MonotoneShortSlotsEfcSubsidies
import AFTD.Kb.GameTheoryEconomics.AllocationIsEfc
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# singleton_threshold_efc_envy_freeable

Topic: fair_division   Node: 24e14fee9fcf

Provenance: original. Related work: OP-4563. Application of monotone_short_slots_efc_subsidies to the singleton ranking condition. Related to arXiv:2610.14994, Theorem 5.1. Experiment 85124.

Let n agents have monotone nonnegative valuations for m indivisible goods. Fix natural numbers t and c with 0 < t < n, a specified group I of at most c−t agents, and a number of goods m between (n−t)(c+1)+t(t+1) and (n−t)(c+1)+tc inclusive. For each agent outside I and each set X of c+1 goods, suppose at most c singleton goods are valued strictly above X. Then some complete allocation is envy-free up to c goods and admits nonnegative subsidies eliminating envy.
-/

open Finset

theorem singleton_threshold_efc_envy_freeable {n m t c : ℕ} (ht : 0 < t)
    (htn : t < n) (I : Finset (Fin n)) (hc : t+I.card ≤ c)
    (lo : (n-t)*(c+1)+(t+1)*t ≤ m) (hi : m ≤ (n-t)*(c+1)+t*c)
    (v : Fin n → Finset (Fin m) → ℝ) (hv : ∀ i, is_monotone_valuation (v i))
    (rank : ∀ i ∉ I, ∀ X, (X : Finset (Fin m)).card = c+1 →
      (univ.filter fun g : Fin m => v i X < v i {g}).card ≤ c) :
    ∃ A : Fin m → Fin n, allocation_is_efc c v A ∧ allocation_is_envy_freeable v A := by
  classical
  obtain ⟨A,E,_,paid,small,large,fair⟩ :=
    monotone_short_slots_efc_subsidies ht htn I hc lo hi v hv
  refine ⟨A,?_,paid⟩
  intro i j
  by_cases hi' : i ∈ E ∪ I
  · obtain ⟨R,hR,sz,ok⟩ := fair j
    exact ⟨R,hR,sz,ok i hi'⟩
  by_cases hj : j ∈ E
  · refine ⟨_,Subset.rfl,small j hj,(hv i).2 _ _ (by simp)⟩
  have miss : ∃ g ∈ allocation_bundle A j, v i {g} ≤ v i (allocation_bundle A i) := by
    by_contra! h
    have sub : allocation_bundle A j ⊆
        univ.filter fun g : Fin m => v i (allocation_bundle A i) < v i {g} :=
      fun g hg => mem_filter.mpr ⟨mem_univ _,h g hg⟩
    have b := (card_le_card sub).trans (rank i (fun h => hi' (mem_union_right _ h)) _ (large i (fun h => hi' (mem_union_left _ h))))
    rw [large j hj] at b
    omega
  obtain ⟨g,hg,ok⟩ := miss
  refine ⟨(allocation_bundle A j).erase g,erase_subset _ _,?_,le_trans ((hv i).2 _ _ ?_) ok⟩
  · rw [card_erase_of_mem hg,large j hj]; omega
  intro x hx
  obtain ⟨h,b⟩ := mem_sdiff.mp hx
  exact mem_singleton.mpr (by by_contra he; exact b (mem_erase.mpr ⟨he,h⟩))
