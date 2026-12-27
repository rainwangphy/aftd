import AFTD.Prelude

/-!
# balanced_chain_sparse_grid

Topic: combinatorics   Node: 4be2689c07c5

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, on the size question in Section 7 of arXiv:2612.39219.

Among fewer than p squared divided by two sets, with p at least two, some nonzero residue modulo p occurs fewer than p times as the size divided by two rounded down.
-/

open Finset in
theorem balanced_chain_sparse_grid {α : Type} [DecidableEq α] {p : ℕ}
    (hp : 2 ≤ p) (E : Finset (Finset α)) (small : 2*E.card < p*p) :
    ∃ j : ℕ, 0 < j ∧ j < p ∧ (E.filter (fun S => S.card / 2 % p = j)).card < p := by
  let J := (range p).erase 0
  let f := fun S : Finset α => S.card / 2 % p
  have size : J.card = p-1 := by
    unfold J
    rw [card_erase_of_mem (mem_range.mpr (show 0 < p by omega)), card_range]
  by_contra bad
  have lower : ∀ j ∈ J, p ≤ (E.filter (fun S => f S = j)).card := by
    intro j hj
    obtain ⟨hne, hj⟩ := mem_erase.mp hj
    exact le_of_not_gt (fun e => bad ⟨j, Nat.pos_of_ne_zero hne, mem_range.mp hj, e⟩)
  have many : (p-1)*p ≤ E.card := calc
    _ = ∑ _j ∈ J, p := by rw [sum_const, nsmul_eq_mul, Nat.cast_id, size]
    _ ≤ ∑ j ∈ J, (E.filter (fun S => f S = j)).card := sum_le_sum lower
    _ = (E.filter (fun S => f S ∈ J)).card := sum_card_fiberwise_eq_card_filter E J f
    _ ≤ _ := card_filter_le _ _
  have bound := Nat.mul_le_mul_right p (show p ≤ 2*(p-1) by omega)
  rw [Nat.mul_assoc] at bound
  omega
