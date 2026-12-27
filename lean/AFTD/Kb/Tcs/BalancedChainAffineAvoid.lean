import AFTD.Prelude

/-!
# balanced_chain_affine_avoid

Topic: combinatorics   Node: be7980352967

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, on the size question in Section 7 of arXiv:2612.39219.

Over the field with p elements, take fewer than p affine equations in membership indicators with nonzero right hand sides. If p is prime, t positive, and q choose t is nonzero modulo p, some tp-subset of a ground set of size (q+1)p avoids every equation.
-/

namespace ChainBias

open Finset

private theorem counts {p a b : ℕ} [Fact p.Prime] (hb : 0 < b)
    (s : ℕ) (hs : s < p) :
    ((((a+1)*p-1-s).choose (b*p-s) : ℕ) : ZMod p) =
      if s = 0 then (a.choose b : ZMod p) else 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have e : (a+1)*p-1-s = (p-1-s)+p*a := by
    rw [add_mul,one_mul,mul_comm p a]
    omega
  have sm : p-1-s < p := by omega
  have h := (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := (a+1)*p-1-s) (k := b*p-s) (p := p))
  rw [h,e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt sm]
  by_cases z : s = 0
  · subst s
    rw [if_pos rfl,Nat.sub_zero,Nat.sub_zero,Nat.mul_mod_left,Nat.choose_zero_right,one_mul,
      Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (show p-1 < p by omega),
      zero_add,Nat.mul_div_cancel _ hp]
  · have eb : b*p-s = (p-s)+p*(b-1) := by
      rw [Nat.mul_sub,Nat.mul_one,mul_comm b p]
      have := Nat.le_mul_of_pos_right p hb
      omega
    rw [if_neg z,eb,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show p-s < p by omega),
      Nat.choose_eq_zero_of_lt (show p-1-s < p-s by omega),zero_mul,Nat.cast_zero]

private theorem moment {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {p q t : ℕ} [Fact p.Prime] (ht : 0 < t) (V : Finset α) (hV : V.card = (q+1)*p-1)
    (a : ι → α → ZMod p) (b : ι → ZMod p) (I : Finset ι)
    (S : Finset α) (hs : S ⊆ V) (hd : S.card + I.card < p) :
    (∑ Y ∈ (V.powersetCard (t*p)).filter (S ⊆ ·),
      ∏ i ∈ I, (b i - ∑ j ∈ Y, a i j)) =
      if S = ∅ then (∏ i ∈ I, b i) * (q.choose t : ZMod p) else 0 := by
  induction I using Finset.induction_on generalizing S with
  | empty =>
    simp only [prod_empty, sum_const, nsmul_eq_mul, mul_one]
    have hp := (Fact.out : p.Prime).pos
    have sz : S.card ≤ t*p := le_trans (show S.card ≤ p by omega) (Nat.le_mul_of_pos_left p ht)
    rw [card_filter_powersetCard_subset S V (t*p) hs sz,hV,counts ht S.card (by omega)]
    simp
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi] at hd
    let C := (V.powersetCard (t*p)).filter (S ⊆ ·)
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
          have he : C.filter (j ∈ ·) = (V.powersetCard (t*p)).filter (insert j S ⊆ ·) := by
            ext Y
            simp only [C, mem_filter, insert_subset_iff]
            tauto
          have hdeg : (insert j S).card + I.card < p := by
            have := card_insert_le j S
            omega
          have hz : (∑ Y ∈ (V.powersetCard (t*p)).filter (insert j S ⊆ ·), P Y) = 0 := by
            simpa only [P, insert_ne_empty, if_false] using
              ih (insert j S) (insert_subset_iff.mpr ⟨hj, hs⟩) hdeg
          rw [← sum_filter, he, ← mul_sum, hz, mul_zero]
    simp only [prod_insert hi, sub_mul, sum_sub_distrib]
    rw [lin, sub_zero, ← mul_sum, ih S hs (by omega)]
    split <;> simp [mul_assoc]


end ChainBias

open Finset in
theorem balanced_chain_affine_avoid {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {p q t : ℕ} [Fact p.Prime] (ht : 0 < t) (hc : ¬p ∣ q.choose t)
    (U : Finset α) (hU : U.card = (q+1)*p)
    (I : Finset ι) (hi : I.card < p)
    (a : ι → α → ZMod p) (b : ι → ZMod p) (hb : ∀ i ∈ I, b i ≠ 0) :
    ∃ Y ⊆ U, Y.card = t*p ∧ ∀ i ∈ I, (∑ j ∈ Y, a i j) ≠ b i := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by rw [hU]; positivity)
  have hV : (U.erase x).card = (q+1)*p-1 := by rw [card_erase_of_mem hx,hU]
  have sum := ChainBias.moment ht (U.erase x) hV a b I ∅ (empty_subset _) (by simpa using hi)
  rw [if_pos rfl] at sum
  by_contra! cover
  have ne : (∏ i ∈ I, b i) * (q.choose t : ZMod p) ≠ 0 :=
    mul_ne_zero (prod_ne_zero_iff.mpr hb) (mt (ZMod.natCast_eq_zero_iff _ _).mp hc)
  apply ne
  rw [← sum]
  apply sum_eq_zero
  intro Y hy
  obtain ⟨hY,sz⟩ := mem_powersetCard.mp (mem_filter.mp hy).1
  obtain ⟨i,hi',e⟩ := cover Y (hY.trans (erase_subset _ _)) sz
  exact prod_eq_zero hi' (sub_eq_zero.mpr e.symm)
