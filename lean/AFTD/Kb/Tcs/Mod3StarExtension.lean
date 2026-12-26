import AFTD.Prelude

/-!
# mod3_star_extension

Topic: graphs   Node: 543cc57e879e

Provenance: helper lemma. Auxiliary lemma for the refutation of the universal statement of OP-4300. The graph-independent bounds in arXiv:2612.35798, Section 1 motivate the fixed modulus.

Given a finite set P of at most six objects assigned distinct colors from 23 and a finite set T with at most five forbidden colors per object, T admits an allowed assignment such that for each color the sum of its counts on P and T is either zero or congruent to one modulo three.
-/

namespace In2734
open Finset

theorem star_pick {E : Type} [DecidableEq E] (T : Finset E)
    (ban : E → Finset (Fin 23)) (A : Finset (Fin 23))
    (hb : ∀ e ∈ T, (ban e).card ≤ 5)
    (ha : A.card ≤ 16 ∨ A.card + T.card ≤ 18) (ht : T.Nonempty) :
    ∃ (U : Finset E) (i : Fin 23), U ⊆ T ∧ U.Nonempty ∧ (∀ e ∈ U, i ∉ ban e) ∧
      ((i ∈ A ∧ U.card = 3) ∨ (i ∉ A ∧ U.card = 1)) ∧
      ((insert i A).card ≤ 16 ∨ (insert i A).card + (T \ U).card ≤ 18) := by
  by_cases h : 16 ≤ A.card ∧ 3 ≤ T.card
  · obtain ⟨U, hu, h3⟩ := exists_subset_card_eq h.2
    have hlt : (U.biUnion ban).card < A.card := calc
      _ ≤ ∑ e ∈ U, (ban e).card := card_biUnion_le
      _ ≤ ∑ _e ∈ U, 5 := sum_le_sum fun e he => hb e (hu he)
      _ = 15 := by simp [h3]
      _ < A.card := by omega
    obtain ⟨i, hi, hx⟩ := exists_mem_notMem_of_card_lt_card hlt
    refine ⟨U, i, hu, card_pos.mp (by omega), ?_, .inl ⟨hi, h3⟩, ?_⟩
    · exact fun e he hie => hx (mem_biUnion.mpr ⟨e, he, hie⟩)
    · rw [card_insert_of_mem hi]
      exact .inl (by omega)
  · obtain ⟨e, he⟩ := ht
    have hlt : (A ∪ ban e).card < (univ : Finset (Fin 23)).card := by
      rw [card_univ, Fintype.card_fin]
      have hbound := hb e he
      have hpos : 0 < T.card := card_pos.mpr ⟨e, he⟩
      exact (card_union_le _ _).trans_lt (by omega)
    obtain ⟨i, _, hx⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hi : i ∉ A := fun hi => hx (mem_union.mpr (.inl hi))
    have hi' : i ∉ ban e := fun hi => hx (mem_union.mpr (.inr hi))
    have hu : ({e} : Finset E) ⊆ T := singleton_subset_iff.mpr he
    refine ⟨{e}, i, hu, singleton_nonempty _, by simpa using hi',
      .inr ⟨hi, card_singleton _⟩, ?_⟩
    rw [card_insert_of_notMem hi, card_sdiff_of_subset hu, card_singleton]
    have hpos : 0 < T.card := card_pos.mpr ⟨e, he⟩
    omega

theorem star_aux {E : Type} [DecidableEq E] (T : Finset E)
    (ban : E → Finset (Fin 23)) (A : Finset (Fin 23))
    (hb : ∀ e ∈ T, (ban e).card ≤ 5)
    (ha : A.card ≤ 16 ∨ A.card + T.card ≤ 18) :
    ∃ g : E → Fin 23, (∀ e ∈ T, g e ∉ ban e) ∧ ∀ i,
      let n := (if i ∈ A then 1 else 0) + (T.filter fun e => g e = i).card
      n = 0 ∨ n % 3 = 1 := by
  induction T using Finset.strongInductionOn generalizing A with
  | _ T ih =>
    by_cases ht : T = ∅
    · subst T
      refine ⟨fun _ => 0, by simp, ?_⟩
      intro i
      by_cases h : i ∈ A <;> simp [h]
    obtain ⟨U, i, hu, hne, hb', hs, ha'⟩ :=
      star_pick T ban A hb ha (nonempty_iff_ne_empty.mpr ht)
    obtain ⟨f, hf, hn⟩ := ih (T \ U) (sdiff_ssubset hu hne) (insert i A)
      (fun e he => hb e (mem_sdiff.mp he).1) ha'
    let g : E → Fin 23 := fun e => if e ∈ U then i else f e
    refine ⟨g, ?_, ?_⟩
    · intro e he
      by_cases he' : e ∈ U
      · simpa [g, he'] using hb' e he'
      · simpa [g, he'] using hf e (mem_sdiff.mpr ⟨he, he'⟩)
    intro j
    have hcard : (T.filter fun e => g e = j).card =
        ((T \ U).filter fun e => f e = j).card + (if j = i then U.card else 0) := by
      have heq : (T.filter fun e => g e = j) =
          ((T \ U).filter fun e => f e = j) ∪ (if j = i then U else ∅) := by
        ext e
        by_cases he : e ∈ U
        · by_cases hj : j = i
          · simp [g, he, hu he, hj]
          · simp [g, he, hj, Ne.symm hj]
        · by_cases hj : j = i <;> simp [g, he, hj]
      have hd : Disjoint ((T \ U).filter fun e => f e = j) (if j = i then U else ∅) := by
        split
        · exact sdiff_disjoint.mono_left (filter_subset _ _)
        · simp
      rw [heq, card_union_of_disjoint hd]
      split <;> simp
    specialize hn j
    dsimp only at hn ⊢
    rw [hcard]
    by_cases hj : j = i
    · subst j
      rcases hs with ⟨hi, h3⟩ | ⟨hi, h1⟩
      · simp only [hi, mem_insert_self, eq_self, if_true, h3] at hn ⊢
        omega
      · simp only [hi, mem_insert_self, eq_self, if_false, if_true, h1] at hn ⊢
        omega
    · simpa only [mem_insert, hj, false_or, if_false, add_zero] using hn

end In2734

open Finset In2734 in
theorem mod3_star_extension {E : Type} [DecidableEq E] (P T : Finset E) (c : E → Fin 23)
    (ban : E → Finset (Fin 23)) (hb : ∀ e ∈ T, (ban e).card ≤ 5)
    (hp : P.card ≤ 6) (hi : Set.InjOn c ↑P) :
    ∃ g : E → Fin 23, (∀ e ∈ T, g e ∉ ban e) ∧ ∀ i,
      let n := (P.filter fun e => c e = i).card + (T.filter fun e => g e = i).card
      n = 0 ∨ n % 3 = 1 := by
  obtain ⟨g, hg, hn⟩ := star_aux T ban (P.image c) hb
    (.inl (card_image_le.trans (hp.trans (by decide))))
  refine ⟨g, hg, ?_⟩
  intro i
  have hcard : (P.filter fun e => c e = i).card = if i ∈ P.image c then 1 else 0 := by
    by_cases h : i ∈ P.image c
    · rw [if_pos h]
      obtain ⟨e, he, hei⟩ := mem_image.mp h
      apply card_eq_one.mpr
      refine ⟨e, ?_⟩
      ext x
      rw [mem_filter, mem_singleton]
      exact ⟨fun hh => hi hh.1 he (hh.2.trans hei.symm), by rintro rfl; exact ⟨he, hei⟩⟩
    · rw [if_neg h, card_eq_zero]
      exact eq_empty_of_forall_notMem fun e he =>
        h (mem_image.mpr ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩)
  simpa only [hcard] using hn i
