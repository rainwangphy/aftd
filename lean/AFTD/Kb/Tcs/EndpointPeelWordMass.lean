import AFTD.Prelude

/-!
# endpoint_peel_word_mass

Topic: graphs   Node: 855fe128a870

Provenance: helper lemma. Auxiliary argument for fixed-core reconstruction, arXiv:2612.02091v1, Corollary 4.6 and Theorem G.4.

Sum the word probabilities over all 2^n endpoint action histories for an n-row array p. In each history the rows are removed from the left or right in the specified order, and each row emits its character independently with weight p_i. Divide by 2^n for the uniform coin law. The final redundant coin is counted.
-/

open Finset

def endpoint_peel_position (n : ℕ) (S : Finset ℕ) (i : Fin n) : Fin n :=
  ⟨if i.val ∈ S then ((range i.val) ∩ S).card else n-1-((range i.val) \ S).card, by
    have hc := card_le_card (inter_subset_left (s₁ := range i.val) (s₂ := S))
    have hi := i.isLt
    simp only [card_range] at hc
    split <;> omega⟩

theorem endpoint_peel_position_injective (n : ℕ) (S : Finset ℕ) :
    Function.Injective (endpoint_peel_position n S) := by
  have sep {i j : Fin n} (hlt : i.val < j.val) :
      endpoint_peel_position n S i ≠ endpoint_peel_position n S j := by
    let L (k : ℕ) := range k ∩ S
    let R (k : ℕ) := range k \ S
    have hL : L i.val ⊆ L j.val := by
      intro a ha
      exact mem_inter.mpr ⟨range_mono hlt.le (mem_inter.mp ha).1,(mem_inter.mp ha).2⟩
    have hR : R i.val ⊆ R j.val := by
      intro a ha
      exact mem_sdiff.mpr ⟨range_mono hlt.le (mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2⟩
    have hLle := card_le_card hL
    have hRle := card_le_card hR
    have htot : (R j.val).card + (L j.val).card = j.val := by
      simpa [R,L] using card_sdiff_add_card_inter (range j.val) S
    have htot' : (R i.val).card + (L i.val).card = i.val := by
      simpa [R,L] using card_sdiff_add_card_inter (range i.val) S
    have hln (hi : i.val ∈ S) : (L i.val).card < (L j.val).card := by
      apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hL,?_⟩)
      intro he
      have hj : i.val ∈ L j.val := by simp [L,hi,hlt]
      rw [← he] at hj
      simpa [L] using hj
    have hrn (hi : i.val ∉ S) : (R i.val).card < (R j.val).card := by
      apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hR,?_⟩)
      intro he
      have hj : i.val ∈ R j.val := by simp [R,hi,hlt]
      rw [← he] at hj
      simpa [R] using hj
    intro he
    have e := congrArg Fin.val he
    change (if i.val ∈ S then (L i.val).card else n-1-(R i.val).card) =
      (if j.val ∈ S then (L j.val).card else n-1-(R j.val).card) at e
    have hj := j.isLt
    by_cases hi : i.val ∈ S <;> by_cases hj' : j.val ∈ S <;>
      simp only [hi,hj',if_true,if_false] at e
    · have := hln hi; omega
    · have := hln hi; omega
    · have := hrn hi; omega
    · have := hrn hi; omega
  intro i j h
  rcases lt_trichotomy i.val j.val with hh|hh|hh
  · exact False.elim (sep hh h)
  · exact Fin.ext hh
  · exact False.elim (sep hh h.symm)

noncomputable def endpoint_peel_order (n : ℕ) (S : Finset ℕ) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (endpoint_peel_position n S)
    ⟨endpoint_peel_position_injective n S, Finite.injective_iff_surjective.mp
      (endpoint_peel_position_injective n S)⟩

open Finset in
noncomputable def endpoint_peel_word_mass {n : ℕ} {A : Type*}
    (p : Fin n → A → ℝ) (w : Fin n → A) : ℝ :=
  ∑ S ∈ (range n).powerset, ∏ i, p (endpoint_peel_order n S i) (w i)
