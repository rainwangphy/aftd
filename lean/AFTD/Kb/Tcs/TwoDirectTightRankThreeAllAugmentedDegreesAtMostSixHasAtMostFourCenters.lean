import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# two_direct_tight_rank_three_all_augmented_degrees_at_most_six_has_at_most_four_centers

Topic: graphs   Node: 4600932165f0

Provenance: helper lemma.

A tight rank-three two-direct-edge system in which every augmented center degree is at most six has at most four centers.
-/

theorem two_direct_tight_rank_three_all_augmented_degrees_at_most_six_has_at_most_four_centers {H L : Type} [DecidableEq H] [DecidableEq L] (C : Finset H) (N : H → Finset L) (a b c d : H) (ac : a ∈ C) (bc : b ∈ C) (cc : c ∈ C) (dc : d ∈ C) (ab : a ≠ b) (cd : c ≠ d) (many : 2 ≤ C.card) (rank : ∀ l, (C.filter (fun i => l ∈ N i)).card ≤ 3) (tight : 3 * (∑ i ∈ C, (N i).card) + 14 + 1 = 3 * (C.biUnion N).card + 15 * (C.card - 1)) (small : ∀ v ∈ C, (N v).card + 2 * (if v = a ∨ v = b then 1 else 0) + 2 * (if v = c ∨ v = d then 1 else 0) ≤ 6) : C.card ≤ 4 := by
  have _ := many
  open Finset in
  have hfiber : ∀ l : L, ((C.sigma N).filter (fun p => p.2 = l)).card = (C.filter (fun i => l ∈ N i)).card := by
    intro l
    apply card_bij (fun p _ => p.1)
    · intro ⟨i, x⟩ hp
      rw [mem_filter] at hp ⊢
      rw [mem_sigma] at hp
      rcases hp with ⟨⟨hi, hx⟩, rfl⟩
      exact ⟨hi, hx⟩
    · intro ⟨i, x⟩ hp ⟨j, y⟩ hq hij
      rw [mem_filter] at hp hq
      rw [mem_sigma] at hp hq
      rcases hp with ⟨⟨_, _⟩, rfl⟩
      rcases hq with ⟨⟨_, _⟩, rfl⟩
      dsimp at hij
      subst hij
      rfl
    · intro i hi
      rw [mem_filter] at hi
      refine ⟨⟨i, l⟩, ?_, rfl⟩
      rw [mem_filter, mem_sigma]
      exact ⟨⟨hi.1, hi.2⟩, rfl⟩
  have hrank : (∑ i ∈ C, (N i).card) ≤ 3 * (C.biUnion N).card := by
    open Finset in
    have hmaps : Set.MapsTo (fun (p : Σ _ : H, L) => p.2) ↑(C.sigma N) ↑(C.biUnion N) := by
      intro ⟨i, x⟩ hp
      rw [mem_coe, mem_sigma] at hp
      rw [mem_coe, mem_biUnion]
      exact ⟨i, hp.1, hp.2⟩
    have hfib := card_eq_sum_card_fiberwise hmaps
    rw [card_sigma] at hfib
    rw [hfib]
    have hstep : (∑ b ∈ C.biUnion N, #{a ∈ C.sigma N | a.snd = b}) ≤ ∑ b ∈ C.biUnion N, 3 := by
      apply sum_le_sum
      intro b _
      rw [hfiber b]
      exact rank b
    rw [sum_const, nsmul_eq_mul] at hstep
    linarith
  have hdeg : (∑ v ∈ C, (N v).card) + 8 ≤ 6 * C.card := by
    open Finset in
    have hsum := sum_le_sum small
    rw [sum_add_distrib, sum_add_distrib] at hsum
    have h1 : (∑ v ∈ C, 2 * (if v = a ∨ v = b then 1 else 0)) = 4 := by
      rw [← mul_sum]
      have hboole : (∑ v ∈ C, if v = a ∨ v = b then 1 else 0) = #{v ∈ C | v = a ∨ v = b} := sum_boole _ C
      have hset : {v ∈ C | v = a ∨ v = b} = {a, b} := by
        ext x
        simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨_, h | h⟩ <;> [left; right] <;> exact h
        · rintro (rfl | rfl)
          · exact ⟨ac, Or.inl rfl⟩
          · exact ⟨bc, Or.inr rfl⟩
      rw [hboole, hset, card_pair ab]
      rfl
    have h2 : (∑ v ∈ C, 2 * (if v = c ∨ v = d then 1 else 0)) = 4 := by
      rw [← mul_sum]
      have hboole : (∑ v ∈ C, if v = c ∨ v = d then 1 else 0) = #{v ∈ C | v = c ∨ v = d} := sum_boole _ C
      have hset : {v ∈ C | v = c ∨ v = d} = {c, d} := by
        ext x
        simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨_, h | h⟩ <;> [left; right] <;> exact h
        · rintro (rfl | rfl)
          · exact ⟨cc, Or.inl rfl⟩
          · exact ⟨dc, Or.inr rfl⟩
      rw [hboole, hset, card_pair cd]
      rfl
    rw [h1, h2] at hsum
    rw [sum_const, nsmul_eq_mul] at hsum
    linarith
  omega
