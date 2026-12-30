import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxSlotAccepts
import AFTD.Kb.GameTheoryEconomics.FiniteAssignmentClosedVacancy
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_slot_augment

Topic: fair_division   Node: d989c125dd89

Provenance: helper lemma. OP-7, first conditions stage. Assignment interpretation of partial EFX with floors. Compare arXiv:2612.45371, Theorem 9 and the jointly vacant pair threshold of Definition 5.

In a finite menu of bundles with one free column e, fix utility floors and nonnegative additive values. From row e close under edges to the non-e seats a row accepts at its floor and against all non-e deletion tests. If the rows other than e can keep their seats with a proposed bundle T in the free column, a full acceptable permutation exists exactly when a row in this fixed closure accepts T against the non-e seats.
-/

namespace EfxReach
open Finset
variable {n m : ℕ}
variable (u : Fin n → Fin m → ℝ) (f : Fin n → ℝ) (X : Fin n → Finset (Fin m)) (e : Fin n)
def closed (B : Finset (Fin n)) : Prop :=
  ∀ i ∈ B, ∀ j, j ≠ e → efx_slot_accepts u f X (univ.erase e) i (X j) → j ∈ B
noncomputable def group : Finset (Fin n) := by
  classical
  exact univ.filter fun i => ∀ B, e ∈ B → closed u f X e B → i ∈ B
lemma inside : e ∈ group u f X e := by
  classical
  exact
    mem_filter.mpr ⟨mem_univ _,fun _ h _ => h⟩
lemma stable : closed u f X e (group u f X e) := by
  classical
  intro i hi j ne h
  apply mem_filter.mpr
  exact ⟨mem_univ _,fun B hb hc => hc i ((mem_filter.mp hi).2 B hb hc) j ne h⟩
lemma restrict {i : Fin n} {T : Finset (Fin m)}
    (h : efx_slot_accepts u f X univ i T) : efx_slot_accepts u f X (univ.erase e) i T :=
  ⟨h.1,fun j _ => h.2 j (mem_univ _)⟩
lemma transfer {i : Fin n} {T B : Finset (Fin m)}
    (h : efx_slot_accepts u f X univ i B) (le : additive_valuation (u i) B ≤ additive_valuation (u i) T) :
    efx_slot_accepts u f X univ i T :=
  ⟨h.1.trans le,fun j hj g hg => (h.2 j hj g hg).trans le⟩
lemma update {i : Fin n} {T B : Finset (Fin m)}
    (h : efx_slot_accepts u f X (univ.erase e) i B)
    (ok : ∀ g ∈ T, additive_valuation (u i) (T.erase g) ≤ additive_valuation (u i) B) :
    efx_slot_accepts u f (Function.update X e T) univ i B := by
  refine ⟨h.1,fun j _ => ?_⟩
  by_cases hj : j = e
  · subst j;simpa using ok
  rw [Function.update_of_ne hj]
  exact h.2 j (mem_erase.mpr ⟨hj,mem_univ _⟩)
end EfxReach
open Finset EfxReach

theorem efx_slot_augment {n m : ℕ} (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g)
    (f : Fin n → ℝ) (X : Fin n → Finset (Fin m)) (e : Fin n) (T : Finset (Fin m))
    (hd : ∀ i, i ≠ e → efx_slot_accepts u f (Function.update X e T) Finset.univ i (X i)) :
    (∃ p : Equiv.Perm (Fin n), ∀ i, efx_slot_accepts u f (Function.update X e T)
       Finset.univ i (Function.update X e T (p i))) ↔
    ∃ a ∈ EfxReach.group u f X e, efx_slot_accepts u f X (Finset.univ.erase e) a T := by
  classical
  let S := group u f X e
  let Y := Function.update X e T
  let R := fun i j => efx_slot_accepts u f Y univ i (Y j)
  have basic (i j) (h : R i j) : efx_slot_accepts u f X (univ.erase e) i (Y j) := by
    refine ⟨h.1,fun k hk => ?_⟩
    have v := h.2 k (mem_univ _)
    rw [show Y k = X k from Function.update_of_ne (mem_erase.mp hk).1 _ _] at v
    exact v
  have same (j) (hj : j ≠ e) : Y j = X j := Function.update_of_ne hj _ _
  have atE : Y e = T := Function.update_self _ _ _
  constructor
  · rintro ⟨p,hp⟩
    have sub : S.image p ⊆ S := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      by_cases h : p i = e
      · rw [h];exact inside u f X e
      have k := basic i (p i) (hp i)
      rw [same _ h] at k
      exact stable u f X e _ hi _ h k
    have eq : S.image p = S := eq_of_subset_of_card_le sub (by
      rw [card_image_of_injective _ p.injective])
    have he : e ∈ S.image p := eq.symm ▸ (inside u f X e : e ∈ S)
    obtain ⟨i,hi,hie⟩ := mem_image.mp he
    have hx := basic _ _ (hp i)
    rw [hie,atE] at hx
    exact ⟨i,hi,hx⟩
  rintro ⟨a,ha,hat⟩
  apply finite_assignment_closed_vacancy R e
  · intro i hi
    unfold R
    rw [same _ hi]
    exact hd i hi
  intro B he hc
  by_contra! no
  have step (i) (hi : i ∈ B) (V : Finset (Fin m))
      (hV : efx_slot_accepts u f X (univ.erase e) i V) :
      efx_slot_accepts u f Y univ i V := by
    by_cases le : additive_valuation (u i) T ≤ additive_valuation (u i) V
    · apply EfxReach.update u f X e hV
      intro g hg
      rw [additive_valuation_erase_of_mem _ _ _ hg]
      exact (sub_le_self _ (hu i g)).trans le
    apply False.elim (no i hi _)
    unfold R
    rw [atE]
    have hlt := (lt_of_not_ge le).le
    apply EfxReach.update u f X e ⟨hV.1.trans hlt,fun j hj g hg => (hV.2 j hj g hg).trans hlt⟩
    intro g hg
    rw [additive_valuation_erase_of_mem _ _ _ hg]
    exact sub_le_self _ (hu i g)
  have cb : closed u f X e B := by
    intro i hi j hj h
    apply hc i hi j hj
    unfold R
    rw [same _ hj]
    exact step i hi _ h
  have hab := (mem_filter.mp ha).2 B he cb
  apply no a hab
  unfold R
  rw [atE]
  exact step a hab T hat
