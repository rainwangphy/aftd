import AFTD.Prelude

/-!
# balanced_chain_random_hits

Topic: combinatorics   Node: 878deb6ec629

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

For a family of sets of size at least a positive L, if its size times 7^L is at most 8^L, the zero labels of an eight-coloring can be supplemented to meet every set using at most one additional label on average.
-/

open Finset in
set_option maxHeartbeats 1600000 in
theorem balanced_chain_random_hits {α : Type} [Fintype α] [DecidableEq α]
    (E : Finset (Finset α)) (L : ℕ) (hL : 0 < L) (size : ∀ S ∈ E, L ≤ S.card)
    (h : E.card * 7^L ≤ 8^L) :
    ∃ U : (α → Fin 8) → Finset α, (∑ f, (U f).card) ≤ Fintype.card (α → Fin 8) ∧
      ∀ f, ∀ S ∈ E, ∃ x ∈ S, f x = 0 ∨ x ∈ U f := by
  classical
  by_cases hE : E.Nonempty
  · obtain ⟨S₀,h₀⟩ := hE
    have hle := (size S₀ h₀).trans S₀.card_le_univ
    have ne : ∀ S ∈ E, ∃ x, x ∈ S := fun S hs => card_pos.mp (hL.trans_le (size S hs))
    have : Nonempty α := ⟨(card_pos.mp (hL.trans_le (size S₀ h₀))).choose⟩
    choose! pick hpick using ne
    let miss (f : α → Fin 8) (S : Finset α) := ∀ x ∈ S, f x ≠ 0
    let M (f : α → Fin 8) := E.filter (miss f)
    refine ⟨fun f => (M f).image pick, ?_, ?_⟩
    · have cap (S : Finset α) (hs : S ∈ E) :
          (univ.filter (fun f : α → Fin 8 => miss f S)).card ≤
            7 ^ L * 8 ^ (Fintype.card α - L) := by
        obtain ⟨T,ht,ct⟩ := exists_subset_card_eq (size S hs)
        let V (x : α) : Finset (Fin 8) := if x ∈ T then univ.erase 0 else univ
        have sub : (univ.filter (fun f : α → Fin 8 => miss f S)) ⊆ Fintype.piFinset V := by
          intro f hf
          refine Fintype.mem_piFinset.mpr (fun x => ?_)
          by_cases hx : x ∈ T
          · rw [show V x = univ.erase 0 by simp [V,hx]]
            exact mem_erase.mpr ⟨(mem_filter.mp hf).2 x (ht hx),mem_univ _⟩
          · simp [V,hx]
        refine (card_le_card sub).trans (le_of_eq ?_)
        rw [Fintype.card_piFinset, ← prod_mul_prod_compl T]
        have hl : (∏ x ∈ T, (V x).card) = ∏ _x ∈ T, 7 := by
          apply prod_congr rfl
          intro x hx
          simp [V,hx,card_erase_of_mem (mem_univ (0 : Fin 8))]
        have hr : (∏ x ∈ Tᶜ, (V x).card) = ∏ _x ∈ Tᶜ, 8 := by
          apply prod_congr rfl
          intro x hx
          simp [V,mem_compl.mp hx]
        rw [hl,hr,prod_const,prod_const,card_compl,ct]
      calc
        _ ≤ ∑ f : α → Fin 8, (M f).card := sum_le_sum (fun _ _ => card_image_le)
        _ = ∑ f : α → Fin 8, ∑ S ∈ E, if miss f S then 1 else 0 := by
          simp only [M,Finset.card_filter]
        _ = ∑ S ∈ E, (univ.filter (fun f : α → Fin 8 => miss f S)).card := by
          rw [sum_comm]
          simp only [Finset.card_filter]
        _ ≤ ∑ _S ∈ E, 7 ^ L * 8 ^ (Fintype.card α - L) := sum_le_sum cap
        _ = E.card * 7 ^ L * 8 ^ (Fintype.card α - L) := by
          rw [sum_const,smul_eq_mul,Nat.mul_assoc]
        _ ≤ 8 ^ L * 8 ^ (Fintype.card α - L) := Nat.mul_le_mul_right _ h
        _ = _ := by rw [← pow_add,Nat.add_sub_of_le hle,Fintype.card_fun,Fintype.card_fin]
    · intro f S hs
      by_cases e : ∃ x ∈ S, f x = 0
      · obtain ⟨x,hx,hz⟩ := e
        exact ⟨x,hx,.inl hz⟩
      exact ⟨pick S,hpick S hs,.inr (mem_image_of_mem pick
        (mem_filter.mpr ⟨hs,fun x hx hx0 => e ⟨x,hx,hx0⟩⟩))⟩
  · have h0 := not_nonempty_iff_eq_empty.mp hE
    exact ⟨fun _ => ∅,by simp,by simp [h0]⟩
