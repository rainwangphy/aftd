import AFTD.Prelude

/-!
# balanced_chain_bulk_hits

Topic: combinatorics   Node: 5324529c8d7d

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

On 2(p+t) sites with p ≤ 3t, an initial set W of at most t/4 sites can be extended to a set of t sites hitting a collection E of sets of size at least L, provided L is positive and 4|E|15^L ≤ t16^L.
-/

open Finset in
private theorem balanced_chain_bulk_zeros_aux {α : Type} [Fintype α] [DecidableEq α] :
    16 * (∑ f : α → Fin 16, (univ.filter (fun x => f x = 0)).card) =
      Fintype.card α * Fintype.card (α → Fin 16) := by
  have hx (x : α) :
      16 * (univ.filter (fun f : α → Fin 16 => f x = 0)).card =
      Fintype.card (α → Fin 16) := by
    have he : (univ.filter (fun f : α → Fin 16 => f x = 0)).card =
        16 ^ (Fintype.card α - 1) := by
      simpa only [Fintype.piFinset_univ, card_univ, Fintype.card_fin] using
        Fintype.card_filter_piFinset_const_eq_of_mem (univ : Finset (Fin 16)) x
          (mem_univ (0 : Fin 16))
    have pos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x⟩
    rw [he, Fintype.card_fun, Fintype.card_fin, Nat.mul_comm, ← pow_succ,
      Nat.sub_add_cancel pos]
  calc
    _ = 16 * (∑ f : α → Fin 16, ∑ x : α, if f x = 0 then 1 else 0) := by
      simp only [sum_boole, Nat.cast_id]
    _ = ∑ x : α, 16 * (univ.filter (fun f : α → Fin 16 => f x = 0)).card := by
      rw [sum_comm, mul_sum]
      simp only [sum_boole, Nat.cast_id]
    _ = _ := by simp only [hx, sum_const, card_univ, smul_eq_mul]

open Finset in
private theorem balanced_chain_bulk_misses_aux {α : Type} [Fintype α] [DecidableEq α]
    (E : Finset (Finset α)) (L t : ℕ) (hL : 0 < L) (size : ∀ S ∈ E, L ≤ S.card)
    (h : 4 * E.card * 15^L ≤ t * 16^L) :
    ∃ U : (α → Fin 16) → Finset α, 4 * (∑ f, (U f).card) ≤ t * Fintype.card (α → Fin 16) ∧
      ∀ f, ∀ S ∈ E, ∃ x ∈ S, f x = 0 ∨ x ∈ U f := by
  classical
  by_cases hE : E.Nonempty
  · obtain ⟨S₀,h₀⟩ := hE
    have hle := (size S₀ h₀).trans S₀.card_le_univ
    have ne : ∀ S ∈ E, ∃ x, x ∈ S := fun S hs => card_pos.mp (hL.trans_le (size S hs))
    have : Nonempty α := ⟨(card_pos.mp (hL.trans_le (size S₀ h₀))).choose⟩
    choose! pick hpick using ne
    let miss (f : α → Fin 16) (S : Finset α) := ∀ x ∈ S, f x ≠ 0
    let M (f : α → Fin 16) := E.filter (miss f)
    refine ⟨fun f => (M f).image pick, ?_, ?_⟩
    · have cap (S : Finset α) (hs : S ∈ E) :
          (univ.filter (fun f : α → Fin 16 => miss f S)).card ≤
            15 ^ L * 16 ^ (Fintype.card α - L) := by
        obtain ⟨T,ht,ct⟩ := exists_subset_card_eq (size S hs)
        let V (x : α) : Finset (Fin 16) := if x ∈ T then univ.erase 0 else univ
        have sub : (univ.filter (fun f : α → Fin 16 => miss f S)) ⊆ Fintype.piFinset V := by
          intro f hf
          refine Fintype.mem_piFinset.mpr (fun x => ?_)
          by_cases hx : x ∈ T
          · rw [show V x = univ.erase 0 by simp [V,hx]]
            exact mem_erase.mpr ⟨(mem_filter.mp hf).2 x (ht hx),mem_univ _⟩
          · simp [V,hx]
        refine (card_le_card sub).trans (le_of_eq ?_)
        rw [Fintype.card_piFinset, ← prod_mul_prod_compl T]
        have hl : (∏ x ∈ T, (V x).card) = ∏ _x ∈ T, 15 := by
          apply prod_congr rfl
          intro x hx
          simp [V,hx,card_erase_of_mem (mem_univ (0 : Fin 16))]
        have hr : (∏ x ∈ Tᶜ, (V x).card) = ∏ _x ∈ Tᶜ, 16 := by
          apply prod_congr rfl
          intro x hx
          simp [V,mem_compl.mp hx]
        rw [hl,hr,prod_const,prod_const,card_compl,ct]
      have bound : (∑ f : α → Fin 16, ((M f).image pick).card) ≤
          E.card * 15 ^ L * 16 ^ (Fintype.card α - L) := by
        calc
          _ ≤ ∑ f : α → Fin 16, (M f).card := sum_le_sum (fun _ _ => card_image_le)
          _ = ∑ f : α → Fin 16, ∑ S ∈ E, if miss f S then 1 else 0 := by
            simp only [M,Finset.card_filter]
          _ = ∑ S ∈ E, (univ.filter (fun f : α → Fin 16 => miss f S)).card := by
            rw [sum_comm]
            simp only [Finset.card_filter]
          _ ≤ ∑ _S ∈ E, 15 ^ L * 16 ^ (Fintype.card α - L) := sum_le_sum cap
          _ = E.card * 15 ^ L * 16 ^ (Fintype.card α - L) := by
            rw [sum_const,smul_eq_mul,Nat.mul_assoc]
      calc
        _ ≤ 4 * (E.card * 15 ^ L * 16 ^ (Fintype.card α - L)) := Nat.mul_le_mul_left 4 bound
        _ = 4 * E.card * 15 ^ L * 16 ^ (Fintype.card α - L) := by simp only [Nat.mul_assoc]
        _ ≤ t * 16 ^ L * 16 ^ (Fintype.card α - L) := Nat.mul_le_mul_right _ h
        _ = _ := by
          rw [Nat.mul_assoc,← pow_add,Nat.add_sub_of_le hle,Fintype.card_fun,Fintype.card_fin]
    · intro f S hs
      by_cases e : ∃ x ∈ S, f x = 0
      · obtain ⟨x,hx,hz⟩ := e
        exact ⟨x,hx,.inl hz⟩
      exact ⟨pick S,hpick S hs,.inr (mem_image_of_mem pick
        (mem_filter.mpr ⟨hs,fun x hx hx0 => e ⟨x,hx,hx0⟩⟩))⟩
  · have h0 := not_nonempty_iff_eq_empty.mp hE
    exact ⟨fun _ => ∅,by simp,by simp [h0]⟩

open Finset in
set_option maxHeartbeats 1600000 in
theorem balanced_chain_bulk_hits {p t L : ℕ} (W : Finset (Fin (2*(p+t))))
    (E : Finset (Finset (Fin (2*(p+t))))) (tp : p ≤ 3*t) (hL : 0 < L)
    (w : 4 * W.card ≤ t) (size : ∀ S ∈ E, L ≤ S.card)
    (h : 4 * E.card * 15^L ≤ t*16^L) :
    ∃ P : Finset (Fin (2*(p+t))), W ⊆ P ∧ P.card = t ∧
      ∀ S ∈ E, ∃ x ∈ S, x ∈ P := by
  classical
  let Z (f : Fin (2*(p+t)) → Fin 16) := univ.filter (fun x => f x = 0)
  obtain ⟨U,hu,hit⟩ := balanced_chain_bulk_misses_aux E L t hL size h
  let N := Fintype.card (Fin (2*(p+t)) → Fin 16)
  have hz : 16 * (∑ f, (Z f).card) ≤ 8 * (t * N) := by
    have sz : Fintype.card (Fin (2*(p+t))) ≤ 8 * t := by
      rw [Fintype.card_fin]
      omega
    calc
      _ = Fintype.card (Fin (2*(p+t))) * N := balanced_chain_bulk_zeros_aux
      _ ≤ 8 * t * N := Nat.mul_le_mul_right N sz
      _ = _ := Nat.mul_assoc _ _ _
  have hw : 4 * (W.card * N) ≤ t * N := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right N w
  change 4 * (∑ f, (U f).card) ≤ t * N at hu
  have hsum : (∑ f : Fin (2*(p+t)) → Fin 16, (W.card + (Z f).card + (U f).card)) ≤
      ∑ _f : Fin (2*(p+t)) → Fin 16, t := by
    simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul]
    change N * W.card + (∑ f, (Z f).card) + (∑ f, (U f).card) ≤ N * t
    rw [Nat.mul_comm N W.card, Nat.mul_comm N t]
    omega
  obtain ⟨f,_,hf⟩ := Finset.exists_le_of_sum_le univ_nonempty hsum
  have hsmall : (W ∪ Z f ∪ U f).card ≤ t :=
    (card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _) le_rfl).trans hf)
  have ht : t ≤ (univ : Finset (Fin (2*(p+t)))).card := by
    rw [card_univ,Fintype.card_fin]
    omega
  obtain ⟨P,hsub,_,hc⟩ := exists_subsuperset_card_eq (subset_univ _) hsmall ht
  refine ⟨P,fun _ hx => hsub (mem_union_left _ (mem_union_left _ hx)),hc,?_⟩
  intro S hs
  obtain ⟨x,hx,hx0⟩ := hit f S hs
  refine ⟨x,hx,hsub ?_⟩
  rcases hx0 with hz0 | hu0
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hz0⟩))
  · exact mem_union_right _ hu0
