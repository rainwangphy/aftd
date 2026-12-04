import AFTD.Prelude
import AFTD.Kb.Tcs.FinsetTransversalNumber

/-!
# finset_transversal_number_support_formula

Topic: combinatorics   Node: e9f400b14748

Provenance: helper lemma. Support-polynomial representation, arXiv:2612.00371 section 7.1; used for the finite two-deletion obstruction.

The transversal number equals the smallest cardinality of a support-index set covering the active lists using only nonempty support classes.
-/

theorem finset_transversal_number_support_formula (m k N : ℕ) (support : Fin k → Finset (Fin m)) (counts : Fin k → ℕ)
    (hcounts : ∀ i, counts i ≤ N) (J : Finset (Fin m)) :
    finset_transversal_number (J.image (fun j => (Finset.univ : Finset (Fin k × Fin N)).filter
        (fun c => c.2.val < counts c.1 ∧ j ∈ support c.1))) =
      sInf {n : ℕ | ∃ T : Finset (Fin k), T.card = n ∧
        (∀ i ∈ T, 0 < counts i) ∧ (∀ j ∈ J, ∃ i ∈ T, j ∈ support i)} := by
  classical
  let lists := fun j => (Finset.univ : Finset (Fin k × Fin N)).filter
        (fun c => c.2.val < counts c.1 ∧ j ∈ support c.1)
  have extract (X : Finset (Fin k × Fin N))
      (hX : ∀ B ∈ J.image lists, (X ∩ B).Nonempty) :
      ∃ T : Finset (Fin k), T.card ≤ X.card ∧
        (∀ i ∈ T, 0 < counts i) ∧ (∀ j ∈ J, ∃ i ∈ T, j ∈ support i) := by
    let X' := X.filter (fun c => c.2.val < counts c.1)
    let T := X'.image Prod.fst
    refine ⟨T, ?_, ?_, ?_⟩
    · exact (Finset.card_image_le).trans (Finset.card_filter_le _ _)
    · intro i hi
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hi
      have hc' : c.2.val < counts c.1 := (Finset.mem_filter.mp hc).2
      exact Nat.zero_lt_of_lt hc'
    · intro j hj
      have h := hX (lists j) (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
      obtain ⟨c, hc⟩ := h
      obtain ⟨hcX, hcL⟩ := Finset.mem_inter.mp hc
      have hc' := (Finset.mem_filter.mp hcL).2
      exact ⟨c.1, Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hcX, hc'.1⟩, rfl⟩, hc'.2⟩
  have realize (T : Finset (Fin k)) (hpos : ∀ i ∈ T, 0 < counts i)
      (hcover : ∀ j ∈ J, ∃ i ∈ T, j ∈ support i) :
      ∃ X : Finset (Fin k × Fin N), (∀ B ∈ J.image lists, (X ∩ B).Nonempty) ∧ X.card = T.card := by
    let f : {i // i ∈ T} → Fin k × Fin N := fun i =>
      (i.val, ⟨0, lt_of_lt_of_le (hpos i.val i.property) (hcounts i.val)⟩)
    have hinj : Function.Injective f := by
      intro a b h
      apply Subtype.ext
      exact congrArg Prod.fst h
    let X := T.attach.image f
    refine ⟨X, ?_, ?_⟩
    · intro B hB
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨i, hi, hs⟩ := hcover j hj
      let a : {i // i ∈ T} := ⟨i, hi⟩
      refine ⟨f a, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨a, Finset.mem_attach _ _, rfl⟩, ?_⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos i hi, hs⟩
    · simpa [X] using Finset.card_image_of_injective T.attach hinj
  unfold finset_transversal_number
  change sInf {n : ℕ | ∃ X : Finset (Fin k × Fin N), (∀ B ∈ J.image lists, (X ∩ B).Nonempty) ∧ X.card = n} = _
  by_cases hex : ∃ T : Finset (Fin k), (∀ i ∈ T, 0 < counts i) ∧ (∀ j ∈ J, ∃ i ∈ T, j ∈ support i)
  · obtain ⟨T, htpos, htcover⟩ := hex
    obtain ⟨X, hx, hxcard⟩ := realize T htpos htcover
    have hleft : ({n : ℕ | ∃ X : Finset (Fin k × Fin N), (∀ B ∈ J.image lists, (X ∩ B).Nonempty) ∧ X.card = n} : Set ℕ).Nonempty := ⟨X.card, X, hx, rfl⟩
    have hright : ({n : ℕ | ∃ T : Finset (Fin k), T.card = n ∧ (∀ i ∈ T, 0 < counts i) ∧ (∀ j ∈ J, ∃ i ∈ T, j ∈ support i)} : Set ℕ).Nonempty := ⟨T.card, T, rfl, htpos, htcover⟩
    obtain ⟨X₀, hx₀, hx₀card⟩ := Nat.sInf_mem hleft
    obtain ⟨T₀, ht₀card, ht₀pos, ht₀cover⟩ := Nat.sInf_mem hright
    obtain ⟨T', ht'le, ht'pos, ht'cover⟩ := extract X₀ hx₀
    obtain ⟨X', hx', hx'card⟩ := realize T₀ ht₀pos ht₀cover
    apply le_antisymm
    · calc
        _ ≤ X'.card := Nat.sInf_le (s := {n : ℕ | ∃ X : Finset (Fin k × Fin N), (∀ B ∈ J.image lists, (X ∩ B).Nonempty) ∧ X.card = n}) ⟨X', hx', rfl⟩
        _ = T₀.card := hx'card
        _ = _ := ht₀card
    · calc
        _ ≤ T'.card := Nat.sInf_le (s := {n : ℕ | ∃ T : Finset (Fin k), T.card = n ∧ (∀ i ∈ T, 0 < counts i) ∧ (∀ j ∈ J, ∃ i ∈ T, j ∈ support i)}) ⟨T', rfl, ht'pos, ht'cover⟩
        _ ≤ X₀.card := ht'le
        _ = _ := hx₀card
  · have hleft : ({n : ℕ | ∃ X : Finset (Fin k × Fin N), (∀ B ∈ J.image lists, (X ∩ B).Nonempty) ∧ X.card = n} : Set ℕ) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨X, hx, _⟩ := hn
      obtain ⟨T, _, hp, hc⟩ := extract X hx
      exact hex ⟨T, hp, hc⟩
    have hright : ({n : ℕ | ∃ T : Finset (Fin k), T.card = n ∧ (∀ i ∈ T, 0 < counts i) ∧ (∀ j ∈ J, ∃ i ∈ T, j ∈ support i)} : Set ℕ) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨T, _, hp, hc⟩ := hn
      exact hex ⟨T, hp, hc⟩
    rw [hleft, hright]
