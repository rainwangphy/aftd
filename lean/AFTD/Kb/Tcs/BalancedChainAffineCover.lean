import AFTD.Prelude

/-!
# balanced_chain_affine_cover

Topic: combinatorics   Node: 8ddc5d1e7fab

Provenance: helper lemma. Polynomial method for OP-4444. Related to Theorem 3 of Lower Bounds on Balancing Sets and Depth-2 Threshold Circuits, https://doi.org/10.4230/LIPIcs.ICALP.2019.72 and the slice method of arXiv:1708.02037.

On a universe of size 2p for a prime p, suppose a family of equations over the field of p elements, each equating a weighted sum of membership indicators to a nonzero constant, covers every p-element subset. Then there are at least p equations.
-/

namespace BalancedChainSlice

open Finset

private theorem full {p : ℕ} [Fact p.Prime] :
    ((Nat.choose (2*p-1) p : ℕ) : ZMod p) = 1 := by
  have hp : p.Prime := Fact.out
  have hp0 := hp.pos
  have hd : (2*p-1)/p = 1 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hp0).mpr
      omega
    · apply (Nat.le_div_iff_mul_le hp0).mpr
      omega
  have he := (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2*p-1) (k := p) (p := p))
  simpa [hd, Nat.div_self hp0] using he

-- Requiring a support S corresponds to multiplying by the squarefree monomial on S.
-- On the p-slice of 2p-1 labels, all nonconstant monomials below degree p sum to zero.
private theorem moment {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {p : ℕ} [Fact p.Prime] (V : Finset α) (hV : V.card = 2*p-1)
    (a : ι → α → ZMod p) (b : ι → ZMod p) (I : Finset ι)
    (S : Finset α) (hs : S ⊆ V) (hd : S.card + I.card < p) :
    (∑ Y ∈ (V.powersetCard p).filter (S ⊆ ·),
      ∏ i ∈ I, (b i - ∑ j ∈ Y, a i j)) =
      if S = ∅ then ∏ i ∈ I, b i else 0 := by
  induction I using Finset.induction_on generalizing S with
  | empty =>
    simp only [prod_empty, sum_const, nsmul_eq_mul, mul_one]
    rw [card_filter_powersetCard_subset S V p hs (by omega), hV]
    by_cases he : S = ∅
    · simpa [he] using (full (p := p))
    rw [if_neg he, ZMod.natCast_eq_zero_iff]
    have hp : p.Prime := Fact.out
    have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
    exact hp.dvd_choose (by omega) (by omega) (by omega)
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi] at hd
    let C := (V.powersetCard p).filter (S ⊆ ·)
    let P (Y : Finset α) := ∏ l ∈ I, (b l - ∑ j ∈ Y, a l j)
    have lin : (∑ Y ∈ C, (∑ j ∈ Y, a i j) * P Y) = 0 := by
      calc
        _ = ∑ Y ∈ C, ∑ j ∈ V, if j ∈ Y then a i j * P Y else 0 := by
          refine sum_congr rfl fun Y hy => ?_
          have hY := (mem_powersetCard.mp (mem_filter.mp hy).1).1
          have he : V.filter (· ∈ Y) = Y := by
            ext j
            exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨hY h, h⟩⟩
          rw [sum_mul, ← sum_filter, he]
        _ = 0 := by
          rw [sum_comm]
          refine sum_eq_zero fun j hj => ?_
          have he : C.filter (j ∈ ·) = (V.powersetCard p).filter (insert j S ⊆ ·) := by
            ext Y
            simp only [C, mem_filter, insert_subset_iff]
            tauto
          have hdeg : (insert j S).card + I.card < p := by
            have := card_insert_le j S
            omega
          have hz : (∑ Y ∈ (V.powersetCard p).filter (insert j S ⊆ ·), P Y) = 0 := by
            simpa only [P, insert_ne_empty, if_false] using
              ih (insert j S) (insert_subset_iff.mpr ⟨hj, hs⟩) hdeg
          rw [← sum_filter, he, ← mul_sum, hz, mul_zero]
    simp only [prod_insert hi, sub_mul, sum_sub_distrib]
    rw [lin, sub_zero, ← mul_sum, ih S hs (by omega)]
    split <;> simp

end BalancedChainSlice

open Finset in

theorem balanced_chain_affine_cover {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {p : ℕ} [Fact p.Prime] (U : Finset α) (hU : U.card = 2*p) (I : Finset ι)
    (a : ι → α → ZMod p) (b : ι → ZMod p) (hb : ∀ i ∈ I, b i ≠ 0)
    (cover : ∀ Y : Finset α, Y ⊆ U → Y.card = p →
      ∃ i ∈ I, (∑ j ∈ Y, a i j) = b i) :
    p ≤ I.card := by
  by_contra! hlt
  have hp : p.Prime := Fact.out
  have hp0 := hp.pos
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < U.card by omega)
  have hV : (U.erase x).card = 2*p-1 := by rw [card_erase_of_mem hx, hU]
  have hsum := BalancedChainSlice.moment (U.erase x) hV a b I ∅ (empty_subset _) (by simpa)
  rw [if_pos rfl] at hsum
  apply (prod_ne_zero_iff.mpr hb)
  rw [← hsum]
  refine sum_eq_zero fun Y hy => ?_
  obtain ⟨hY, hc⟩ := mem_powersetCard.mp (mem_filter.mp hy).1
  obtain ⟨i, hi, he⟩ := cover Y (hY.trans (erase_subset _ _)) hc
  exact prod_eq_zero hi (sub_eq_zero.mpr he.symm)
