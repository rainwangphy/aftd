import AFTD.Prelude

/-!
# balanced_chain_random_zeros

Topic: combinatorics   Node: a846f5f2fd8a

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

Random zero labels among all eight-colorings have total count equal to one eighth of the number of labels times the number of colorings.
-/

open Finset in
set_option maxHeartbeats 1600000 in
theorem balanced_chain_random_zeros {α : Type} [Fintype α] [DecidableEq α] :
    8 * (∑ f : α → Fin 8, (univ.filter (fun x => f x = 0)).card) =
      Fintype.card α * Fintype.card (α → Fin 8) := by
  have hx (x : α) :
      8 * (univ.filter (fun f : α → Fin 8 => f x = 0)).card =
      Fintype.card (α → Fin 8) := by
    have he : (univ.filter (fun f : α → Fin 8 => f x = 0)).card =
        8 ^ (Fintype.card α - 1) := by
      simpa only [Fintype.piFinset_univ, card_univ, Fintype.card_fin] using
        Fintype.card_filter_piFinset_const_eq_of_mem (univ : Finset (Fin 8)) x
          (mem_univ (0 : Fin 8))
    have pos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x⟩
    rw [he, Fintype.card_fun, Fintype.card_fin, Nat.mul_comm, ← pow_succ,
      Nat.sub_add_cancel pos]
  calc
    _ = 8 * (∑ f : α → Fin 8, ∑ x : α, if f x = 0 then 1 else 0) := by
      simp only [sum_boole, Nat.cast_id]
    _ = ∑ x : α, 8 * (univ.filter (fun f : α → Fin 8 => f x = 0)).card := by
      rw [sum_comm, mul_sum]
      simp only [sum_boole, Nat.cast_id]
    _ = _ := by simp only [hx, sum_const, card_univ, smul_eq_mul]
