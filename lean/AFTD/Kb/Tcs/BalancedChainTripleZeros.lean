import AFTD.Prelude

/-!
# balanced_chain_triple_zeros

Topic: combinatorics   Node: 34d0f291b296

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

With three copies of each label independently colored by eight colors, the total number of labels with all three copies colored zero over all colorings is the number of colorings times the number of labels divided by 512.
-/

open Finset in
set_option maxHeartbeats 1600000 in
theorem balanced_chain_triple_zeros {α : Type} [Fintype α] [DecidableEq α] :
    512 * (∑ f : α × Fin 3 → Fin 8, (univ.filter (fun x : α => ∀ i, f (x,i) = 0)).card) =
      Fintype.card α * Fintype.card (α × Fin 3 → Fin 8) := by
  have hx (x : α) :
      512 * (univ.filter (fun f : α × Fin 3 → Fin 8 => ∀ i, f (x,i) = 0)).card =
        Fintype.card (α × Fin 3 → Fin 8) := by
    let T := ({x} : Finset α) ×ˢ (univ : Finset (Fin 3))
    have ct : T.card = 3 := by simp [T]
    have hle : 3 ≤ Fintype.card (α × Fin 3) := ct.ge.trans T.card_le_univ
    let V (z : α × Fin 3) : Finset (Fin 8) := if z ∈ T then {0} else univ
    have he : (univ.filter (fun f : α × Fin 3 → Fin 8 => ∀ i, f (x,i) = 0)) =
        Fintype.piFinset V := by
      ext f
      rw [mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨_,h⟩ ⟨y,i⟩
        by_cases hy : y = x
        · subst y
          simp [V,T,h i]
        · simp [V,T,Ne.symm hy]
      · intro h
        refine ⟨mem_univ _, fun i => ?_⟩
        simpa [V,T] using h (x,i)
    have hl : (∏ z ∈ T, (V z).card) = ∏ _z ∈ T, 1 := by
      apply prod_congr rfl
      intro z hz
      simp [V,hz]
    have hr : (∏ z ∈ Tᶜ, (V z).card) = ∏ _z ∈ Tᶜ, 8 := by
      apply prod_congr rfl
      intro z hz
      simp [V,mem_compl.mp hz]
    rw [he,Fintype.card_piFinset,← prod_mul_prod_compl T,hl,hr,prod_const,prod_const,
      one_pow,one_mul,card_compl,ct,show (512 : ℕ) = 8^3 by decide,← pow_add,
      Nat.add_sub_of_le hle,Fintype.card_fun,Fintype.card_fin]
  calc
    _ = 512 * (∑ f : α × Fin 3 → Fin 8, ∑ x : α, if ∀ i, f (x,i) = 0 then 1 else 0) := by
      simp only [Finset.card_filter]
    _ = ∑ x : α, 512 * (univ.filter (fun f : α × Fin 3 → Fin 8 => ∀ i, f (x,i) = 0)).card := by
      rw [sum_comm, mul_sum]
      simp only [Finset.card_filter]
    _ = _ := by simp only [hx, sum_const, card_univ, smul_eq_mul]
