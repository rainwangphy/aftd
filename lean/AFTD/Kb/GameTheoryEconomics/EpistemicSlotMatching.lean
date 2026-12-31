import AFTD.Prelude

/-!
# epistemic_slot_matching

Topic: fair_division   Node: d5da16af52b9

Provenance: helper lemma. OP-4721, IN-3658. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Adapt the minimal deficient set in arXiv:2405.14463 Section 3 to allow any reserved slot.

Let A index agents and equally many slots, with arbitrary incidence E. For any designated r in A one can permute the slots within A and choose a group B containing r. All members of B except r receive incident slots and nobody in A outside B is incident to any slot of B. Any slot of B can instead be reserved for r while rematching all other members of B within B.
-/

namespace SlotMatching
open Finset
open scoped Classical
variable {n : ℕ}

-- Extend an injection on T, leaving the complement of A unchanged.
lemma extendOn (A T : Finset (Fin n)) (f : Fin n → Fin n) :
    T ⊆ A → (∀ j ∈ T, f j ∈ A) →
    (∀ i ∈ T, ∀ j ∈ T, f i = f j → i = j) →
    ∃ p : Equiv.Perm (Fin n), (∀ i, i ∉ A → p i = i) ∧ ∀ j ∈ T, p j = f j := by
  induction T using Finset.induction_on with
  | empty =>
    intro _ _ _
    exact ⟨Equiv.refl _, fun _ _ => rfl, by simp⟩
  | @insert x U hx ih =>
    intro sub maps inj
    have inc := subset_insert x U
    have self := mem_insert_self x U
    obtain ⟨p, fixed, hp⟩ := ih (fun _ h => sub (inc h)) (fun j h => maps j (inc h))
      (fun i hi j hj => inj i (inc hi) j (inc hj))
    have px : p x ∈ A := by
      by_contra bad
      have eq : p x = x := p.injective (fixed _ bad)
      exact bad (eq.symm ▸ sub self)
    have fx := maps x self
    refine ⟨p.trans (Equiv.swap (p x) (f x)), ?_, ?_⟩
    · intro i hi
      rw [Equiv.trans_apply, fixed i hi]
      exact Equiv.swap_apply_of_ne_of_ne (fun e => hi (e.symm ▸ px)) (fun e => hi (e.symm ▸ fx))
    · intro i hi
      rcases mem_insert.mp hi with e | old
      · subst i
        rw [Equiv.trans_apply, Equiv.swap_apply_left]
      have ne : i ≠ x := fun e => hx (e ▸ old)
      have n₁ : p i ≠ p x := fun e => ne (p.injective e)
      have n₂ : p i ≠ f x := fun e => ne (inj i (inc old) x self ((hp i old).symm.trans e))
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne n₁ n₂, hp i old]

-- Reserve x for r and use the cardinal inequalities on the remaining slots.
lemma rootedMatching (T : Finset (Fin n)) (N : Fin n → Finset (Fin n))
    (r x : Fin n) (omitR : ∀ j, r ∉ N j)
    (small : ∀ W : Finset (Fin n), W ⊆ T.erase x → W.card ≤ (W.biUnion N).card) :
    ∃ f : Fin n → Fin n, f x = r ∧
      (∀ j ∈ T, f j ≠ r → f j ∈ N j) ∧
      ∀ i ∈ T, ∀ j ∈ T, f i = f j → i = j := by
  let U := T.erase x
  let edges : U → Finset (Fin n) := fun j => N j.val
  have hall : ∀ S : Finset U, S.card ≤ (S.biUnion edges).card := by
    intro S
    have sub : S.image Subtype.val ⊆ U := by
      intro j hj
      obtain ⟨a, _, rfl⟩ := mem_image.mp hj
      exact a.property
    have bound := small _ sub
    rw [card_image_of_injective _ Subtype.coe_injective] at bound
    refine bound.trans (card_le_card ?_)
    intro i hi
    obtain ⟨j, hj, h⟩ := mem_biUnion.mp hi
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hj
    exact mem_biUnion.mpr ⟨a, ha, h⟩
  obtain ⟨g, gi, ge⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' edges).mp hall
  let f (j : Fin n) := if h : j ∈ U then g ⟨j,h⟩ else r
  have inside (j : Fin n) (hj : j ∈ U) : f j = g ⟨j,hj⟩ := dif_pos hj
  have outside (j : Fin n) (hj : j ∉ U) : f j = r := dif_neg hj
  have hit (j : Fin n) (hj : j ∈ U) : f j ∈ N j := by
    rw [inside j hj]
    exact ge ⟨j,hj⟩
  have avoid (j : Fin n) (hj : j ∈ U) : f j ≠ r := by
    intro e
    exact omitR j (e ▸ hit j hj)
  have root (j : Fin n) (hj : j ∈ T) (h : j ∉ U) : j = x := by
    by_contra ne
    exact h (mem_erase.mpr ⟨ne,hj⟩)
  have base := outside x (notMem_erase x T)
  refine ⟨f, base, ?_, ?_⟩
  · intro j hj ne
    exact hit j (mem_erase.mpr ⟨fun e => ne ((congrArg f e).trans base), hj⟩)
  · intro i hi j hj e
    by_cases a : i ∈ U
    · by_cases b : j ∈ U
      · rw [inside i a, inside j b] at e
        exact congrArg Subtype.val (gi e)
      · exact (avoid i a (e.trans (outside j b))).elim
    · by_cases b : j ∈ U
      · exact (avoid j b (e.symm.trans (outside i a))).elim
      · exact (root i hi a).trans (root j hj b).symm

end SlotMatching

open SlotMatching Finset
open scoped Classical

theorem epistemic_slot_matching {n : ℕ} (A : Finset (Fin n)) (r : Fin n) (hr : r ∈ A) (E : Fin n → Fin n → Prop) :
    ∃ B : Finset (Fin n), r ∈ B ∧ B ⊆ A ∧ ∃ p : Equiv.Perm (Fin n),
      (∀ i, i ∉ A → p i = i) ∧ (∀ i ∈ B, i ≠ r → E i (p i)) ∧
      (∀ i ∈ A, i ∉ B → ∀ j ∈ B, ¬ E i (p j)) ∧
      ∀ t ∈ B, ∃ q : Equiv.Perm (Fin n), (∀ i, i ∉ B → q i = i) ∧ q r = t ∧
        ∀ i ∈ B, i ≠ r → E i (p (q i)) := by
  let N (j : Fin n) := (A.erase r).filter fun i => E i j
  have omitR (j : Fin n) : r ∉ N j := fun h => notMem_erase r A (mem_filter.mp h).1
  have bounded (S : Finset (Fin n)) : S.biUnion N ⊆ A.erase r := by
    intro i hi
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hj).1
  -- All slots together are deficient because r was omitted.
  let bad := A.powerset.filter (fun T => (T.biUnion N).card < T.card)
  have seed : bad.Nonempty :=
    ⟨A, mem_filter.mpr ⟨mem_powerset_self A,
      lt_of_le_of_lt (card_le_card (bounded A)) (card_erase_lt_of_mem hr)⟩⟩
  obtain ⟨T, hT, least⟩ := bad.exists_min_image Finset.card seed
  obtain ⟨subT, deficit⟩ := mem_filter.mp hT
  have sub := mem_powerset.mp subT
  let B := insert r (T.biUnion N)
  have rb : r ∈ B := mem_insert_self _ _
  have ba : B ⊆ A := by
    intro i hi
    rcases mem_insert.mp hi with e | h
    · exact e.symm ▸ hr
    · exact (mem_erase.mp (bounded T h)).2
  have size : B.card ≤ T.card :=
    (card_insert_le r (T.biUnion N)).trans (Nat.succ_le_of_lt deficit)
  -- Every x in T can be reserved for r. The image of T fills B by deficiency.
  have assign (x : Fin n) (hx : x ∈ T) :
      ∃ p : Equiv.Perm (Fin n), (∀ i, i ∉ A → p i = i) ∧
        (∀ i ∈ B, p i ∈ T) ∧ (∀ j ∈ T, p.symm j ∈ B) ∧
        p r = x ∧ ∀ i ∈ B, i ≠ r → E i (p i) := by
    have small (W : Finset (Fin n)) (hW : W ⊆ T.erase x) : W.card ≤ (W.biUnion N).card := by
      by_contra h
      have wa : W ⊆ A := fun _ hw => sub ((mem_erase.mp (hW hw)).2)
      have le := least W (mem_filter.mpr ⟨mem_powerset.mpr wa, lt_of_not_ge h⟩)
      exact (not_le_of_gt (lt_of_le_of_lt (card_le_card hW) (card_erase_lt_of_mem hx))) le
    obtain ⟨f, fx, ok, inj⟩ := rootedMatching T N r x omitR small
    have fb (j : Fin n) (hj : j ∈ T) : f j ∈ B := by
      by_cases e : f j = r
      · exact e.symm ▸ rb
      · exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,hj,ok j hj e⟩)
    obtain ⟨s, fixed, extn⟩ := extendOn A T f sub (fun j hj => ba (fb j hj)) inj
    have sb (j : Fin n) (hj : j ∈ T) : s j ∈ B := by
      rw [extn j hj]
      exact fb j hj
    have cover : T.image s = B := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro i hi
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
        exact sb j hj
      · rw [card_image_of_injective _ s.injective]
        exact size
    have back (i : Fin n) (hi : i ∈ B) : s.symm i ∈ T := by
      rw [← cover] at hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      rw [s.symm_apply_apply]
      exact hj
    refine ⟨s.symm, ?_, back, sb, ?_, ?_⟩
    · intro i hi
      apply s.injective
      rw [s.apply_symm_apply]
      exact (fixed i hi).symm
    · apply s.injective
      rw [s.apply_symm_apply, extn x hx, fx]
    · intro i hi ne
      have eq : f (s.symm i) = i := (extn _ (back i hi)).symm.trans (s.apply_symm_apply i)
      have hit := ok _ (back i hi) (fun h => ne (eq.symm.trans h))
      rw [eq] at hit
      exact (mem_filter.mp hit).2
  obtain ⟨x, hx⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) deficit)
  obtain ⟨p, fixed, forward, back, _, good⟩ := assign x hx
  refine ⟨B, rb, ba, p, fixed, good, ?_, ?_⟩
  · intro i hi out j hj e
    have ne : i ≠ r := fun h => out (h.symm ▸ rb)
    exact out (mem_insert_of_mem (mem_biUnion.mpr
      ⟨p j, forward j hj, mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hi⟩, e⟩⟩))
  -- Relabel the second assignment only on B, so that all outsiders stay put.
  · intro t ht
    obtain ⟨u, _, ut, _, ur, ue⟩ := assign (p t) (forward t ht)
    obtain ⟨q, fixedB, relabel⟩ := extendOn B B (fun i => p.symm (u i))
      (fun _ hi => hi) (fun i hi => back _ (ut i hi))
      (fun _ _ _ _ h => u.injective (p.symm.injective h))
    refine ⟨q, fixedB, ?_, ?_⟩
    · rw [relabel r rb, ur, p.symm_apply_apply]
    · intro i hi ne
      rw [relabel i hi, p.apply_symm_apply]
      exact ue i hi ne
