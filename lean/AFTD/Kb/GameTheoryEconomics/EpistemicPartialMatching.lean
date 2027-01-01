import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicSlotMatching

/-!
# epistemic_partial_matching

Topic: fair_division   Node: 94122e0a650b

Provenance: helper lemma. OP-4721, IN-3686. Joint epistemic EFX and reverse epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. The Hall step of epistemic_half_joint_packing. Adapt the indexing of epistemic_slot_matching to unequal numbers of available slots and agents.

For subsets A and G of the same finite index type and a relation E from agents to slots, suppose G is nonempty and each slot in G is incident to an agent in A. There exists a nonempty subset U of A and a permutation p assigning its agents to incident slots in G such that either the cardinalities of U and G are equal, or no agent of A outside U is incident to any slot assigned to U.
-/

namespace PartialSeats
open Finset SlotMatching
open scoped Classical
variable {n : ℕ}

lemma perm_match {T : Finset (Fin n)} {N : Fin n → Finset (Fin n)}
    (hall : ∀ S, S ⊆ T → S.card ≤ (S.biUnion N).card) :
    ∃ p : Equiv.Perm (Fin n), ∀ j ∈ T, p j ∈ N j := by
  let edges : T → Finset (Fin n) := fun j => N j.val
  have bound : ∀ S : Finset T, S.card ≤ (S.biUnion edges).card := by
    intro S
    have sub : S.image Subtype.val ⊆ T := by
      intro j hj
      obtain ⟨a,_,rfl⟩ := mem_image.mp hj
      exact a.property
    have h := hall _ sub
    rw [card_image_of_injective _ Subtype.coe_injective] at h
    refine h.trans (card_le_card ?_)
    intro i hi
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    exact mem_biUnion.mpr ⟨a,ha,h⟩
  obtain ⟨g,gi,ge⟩ := (all_card_le_biUnion_card_iff_existsInjective' edges).mp bound
  let f (x) := if h : x ∈ T then g ⟨x,h⟩ else x
  have e (x) (h : x ∈ T) : f x = g ⟨x,h⟩ := dif_pos h
  have inj : ∀ i ∈ T, ∀ j ∈ T, f i = f j → i = j := by
    intro i hi j hj eq
    rw [e i hi,e j hj] at eq
    exact congrArg Subtype.val (gi eq)
  obtain ⟨p,_,hp⟩ := extendOn univ T f (subset_univ _) (fun _ _ => mem_univ _) inj
  refine ⟨p,?_⟩
  intro j hj
  rw [hp _ hj,e j hj]
  exact ge ⟨j,hj⟩

lemma submatch {G : Finset (Fin n)} (N : Fin n → Finset (Fin n))
    (many : G.Nonempty) (hit : ∀ j ∈ G, (N j).Nonempty) :
    ∃ (B : Finset (Fin n)) (p : Equiv.Perm (Fin n)),
      B.Nonempty ∧ B ⊆ G ∧ (∀ j ∈ B, p j ∈ N j) ∧
      (B = G ∨ B.biUnion N ⊆ B.image p) := by
  by_cases h : ∀ S, S ⊆ G → S.card ≤ (S.biUnion N).card
  · obtain ⟨p,hp⟩ := perm_match h
    exact ⟨G,p,many,Subset.rfl,hp,Or.inl rfl⟩
  push Not at h
  obtain ⟨S,s,h⟩ := h
  let bad := G.powerset.filter fun T => (T.biUnion N).card < T.card
  obtain ⟨T,b,least⟩ := bad.exists_min_image Finset.card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr s,h⟩⟩
  obtain ⟨sub,deficit⟩ := mem_filter.mp b
  have inside := mem_powerset.mp sub
  have positive : 0 < T.card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp positive
  obtain ⟨r,hr⟩ := hit x (inside hx)
  have pos : 0 < (T.biUnion N).card := card_pos.mpr ⟨r,mem_biUnion.mpr ⟨x,hx,hr⟩⟩
  let B := T.erase x
  have decrease : B.card = T.card - 1 := card_erase_of_mem hx
  have hall (W) (w : W ⊆ B) : W.card ≤ (W.biUnion N).card := by
    by_contra! no
    have ug := w.trans ((erase_subset _ _).trans inside)
    have ge := least W (mem_filter.mpr ⟨mem_powerset.mpr ug,no⟩)
    have le := card_le_card w
    omega
  obtain ⟨p,hp⟩ := perm_match hall
  refine ⟨B,p,card_pos.mp (by omega),(erase_subset _ _).trans inside,hp,Or.inr ?_⟩
  have into : B.image p ⊆ T.biUnion N := by
    intro i h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact mem_biUnion.mpr ⟨j,(mem_erase.mp hj).2,hp j hj⟩
  have eq : B.image p = T.biUnion N := eq_of_subset_of_card_le into
    (by rw [card_image_of_injective _ p.injective]; omega)
  rw [eq]
  intro i hi
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨j,(mem_erase.mp hj).2,h⟩

end PartialSeats
open PartialSeats Finset

theorem epistemic_partial_matching {n : ℕ} (A G : Finset (Fin n))
    (E : Fin n → Fin n → Prop) (many : G.Nonempty) (hit : ∀ j ∈ G, ∃ i ∈ A, E i j) :
    ∃ (U : Finset (Fin n)) (p : Equiv.Perm (Fin n)),
      U.Nonempty ∧ U ⊆ A ∧ (∀ i ∈ U, p i ∈ G ∧ E i (p i)) ∧
      (U.card = G.card ∨ ∀ i ∈ A, i ∉ U → ∀ j ∈ U, ¬ E i (p j)) := by
  classical
  let N (j) := A.filter fun i => E i j
  have ok (j) (h : j ∈ G) : (N j).Nonempty := by
    obtain ⟨i,a,b⟩ := hit j h
    exact ⟨i,mem_filter.mpr ⟨a,b⟩⟩
  obtain ⟨B,p,b,sub,hp,alt⟩ := submatch N many ok
  refine ⟨B.image p,p.symm,b.image _,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp (hp _ hj)).1
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [p.symm_apply_apply]
    exact ⟨sub hj,(mem_filter.mp (hp j hj)).2⟩
  rcases alt with e|h
  · left
    rw [card_image_of_injective _ p.injective,e]
  right
  intro i hi ni j hj incident
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
  rw [p.symm_apply_apply] at incident
  exact ni (h (mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨hi,incident⟩⟩))
