import AFTD.Prelude

/-!
# balanced_chain_separator_span

Topic: combinatorics   Node: 03843a890e8f

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, from the gap in size in §7 of arXiv:2612.39219.

Given finite sets S and T of natural numbers, a strictly increasing natural-valued function f on the naturals and a positive length l, if |S| > (|T|+1)l then some x,y in S satisfy x+l ≤ y and no element of T belongs to the half-open interval from f(x) inclusive to f(y) exclusive.
-/

open Finset in

theorem balanced_chain_separator_span (S T : Finset ℕ) (f : ℕ → ℕ) (hf : StrictMono f)
    (l : ℕ) (hl : 0 < l) (hbig : (T.card+1)*l < S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x+l ≤ y ∧ ∀ c ∈ T, c < f x ∨ f y ≤ c := by
  let before (x : ℕ) := T.filter (· < f x)
  let tag (x : ℕ) := ((before x).card, x % l)
  have small : ((range (T.card+1)) ×ˢ range l).card < S.card := by
    rw [card_product, card_range, card_range]
    exact hbig
  have pair (x y : ℕ) (lt : x < y) (eq : tag x = tag y) :
      x+l ≤ y ∧ ∀ c ∈ T, c < f x ∨ f y ≤ c := by
    have hmod : x ≡ y [MOD l] := congrArg Prod.snd eq
    have hcard : (before x).card = (before y).card := congrArg Prod.fst eq
    have sub : before x ⊆ before y := by
      intro c hc
      obtain ⟨ht, hx⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨ht, hx.trans (hf lt)⟩
    have he := eq_of_subset_of_card_le sub hcard.ge
    refine ⟨hmod.add_le_of_lt lt, ?_⟩
    intro c hc
    rcases lt_or_ge c (f y) with u | u
    · have h : c ∈ before y := mem_filter.mpr ⟨hc,u⟩
      rw [← he] at h
      exact .inl (mem_filter.mp h).2
    · exact .inr u
  have maps : ∀ i : ℕ, tag i ∈ (range (T.card+1)) ×ˢ range l := by
    intro i
    have hle : (before i).card ≤ T.card := card_filter_le T (· < f i)
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle),
      mem_range.mpr (Nat.mod_lt i hl)⟩
  obtain ⟨x,hx,y,hy,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to small
    (f := tag) (fun i _ => maps i)
  rcases ne.lt_or_gt with lt | gt
  · exact ⟨x,hx,y,hy,pair x y lt eq⟩
  · exact ⟨y,hy,x,hx,pair y x gt eq.symm⟩
