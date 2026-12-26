import AFTD.Prelude

/-!
# ef1_fill_singletons

Topic: fair_division   Node: caf2ac521788

Provenance: helper lemma. Helper for OP-4560. Analyze the assumptions on bundles of size at most two in Table 2 of https://hexagonmath.org/2612.03439v2.

Let F and E be equally sized finite subsets of Fin n and Fin m respectively, and let D be a subset of F. Suppose r from Fin n to Fin m maps D into E injectively. Then there is a function f from Fin n to Fin m agreeing with r on D and restricting to a bijection from F onto E.
-/

theorem ef1_fill_singletons {n m : ℕ} (F : Finset (Fin n)) (E : Finset (Fin m))
    (h : F.card = E.card) (D : Finset (Fin n)) (hd : D ⊆ F) (r : Fin n → Fin m)
    (hr : ∀ i ∈ D, r i ∈ E)
    (hj : ∀ i ∈ D, ∀ j ∈ D, r i = r j → i = j) :
    ∃ f : Fin n → Fin m, (∀ i ∈ F, f i ∈ E) ∧ (∀ i ∈ D, f i = r i) ∧
      (∀ i ∈ F, ∀ j ∈ F, f i = f j → i = j) ∧ (∀ x ∈ E, ∃ i ∈ F, f i = x) := by
  have hs : D.image r ⊆ E := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hr i hi
  have hinj : Set.InjOn r ↑D := fun i hi j hj' he => hj i hi j hj' he
  have hc : (F \ D).card = (E \ D.image r).card := by
    rw [Finset.card_sdiff_of_subset hd, Finset.card_sdiff_of_subset hs,
      Finset.card_image_of_injOn hinj, h]
  let e : ↥(F \ D) ≃ ↥(E \ D.image r) := Finset.equivOfCardEq hc
  let f (i : Fin n) : Fin m := if hi : i ∈ F \ D then (e ⟨i, hi⟩).val else r i
  have fixed (i : Fin n) (hi : i ∈ D) : f i = r i := by
    have ho : i ∉ F \ D := fun hh => (Finset.mem_sdiff.mp hh).2 hi
    exact dif_neg ho
  have fresh (i : Fin n) (hi : i ∈ F \ D) : f i = (e ⟨i, hi⟩).val := dif_pos hi
  have maps (i : Fin n) (hi : i ∈ F) : f i ∈ E := by
    by_cases hi' : i ∈ D
    · rw [fixed i hi']
      exact hr i hi'
    · have ho := Finset.mem_sdiff.mpr ⟨hi, hi'⟩
      rw [fresh i ho]
      exact (Finset.mem_sdiff.mp (e ⟨i, ho⟩).property).1
  have onto (x : Fin m) (hx : x ∈ E) : ∃ i ∈ F, f i = x := by
    by_cases hx' : x ∈ D.image r
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx'
      exact ⟨i, hd hi, fixed i hi⟩
    · obtain ⟨i, hi⟩ := e.surjective ⟨x, Finset.mem_sdiff.mpr ⟨hx, hx'⟩⟩
      exact ⟨i.val, (Finset.mem_sdiff.mp i.property).1,
        (fresh i.val i.property).trans (congrArg Subtype.val hi)⟩
  have himage : F.image f = E := by
    ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact maps i hi
    · exact onto x
  have hf : Set.InjOn f ↑F := Finset.injOn_of_card_image_eq (by rw [himage, h])
  exact ⟨f, maps, fixed, fun _ hi _ hj' he => hf hi hj' he, onto⟩
