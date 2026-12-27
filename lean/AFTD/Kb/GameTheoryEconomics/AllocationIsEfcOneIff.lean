import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.AllocationIsEfc
import AFTD.Kb.GameTheoryEconomics.AllocationIsEf1

/-!
# allocation_is_efc_one_iff

Topic: fair_division   Node: 8925ee45b9a5

Provenance: helper lemma. Sanity check for allocation_is_efc in OP-4563, comparing arXiv:2610.14994 §2.

For any numbers of agents and goods, any real valuations and any complete allocation, EFc with c equal to one is equivalent to EF1.
-/

theorem allocation_is_efc_one_iff {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (A : Fin m → Fin n) : allocation_is_efc 1 v A ↔ allocation_is_ef1 v A := by
  constructor
  · intro h i j
    obtain ⟨R,r,c,w⟩ := h i j
    by_cases e : R = ∅
    · left; simpa [e] using w
    obtain ⟨g,rfl⟩ := Finset.card_eq_one.mp
      (show R.card = 1 by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr e); omega)
    exact Or.inr ⟨g,r (by simp),by simpa [Finset.sdiff_singleton_eq_erase] using w⟩
  intro h i j
  rcases h i j with e | ⟨g,t,w⟩
  · exact ⟨∅,Finset.empty_subset _,by simp,by simpa using e⟩
  exact ⟨{g},Finset.singleton_subset_iff.mpr t,by simp,
    by simpa [Finset.sdiff_singleton_eq_erase] using w⟩
