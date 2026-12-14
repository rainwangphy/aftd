import AFTD.Prelude

/-!
# two_direct_tight_four_centers_degree_six_leaf_profile

Topic: graphs   Node: c908c3ceeb13

Provenance: helper lemma.

A tight four-center rank-three two-edge system with no private leaves and all augmented degrees six has exactly six leaves: four meet three centers and two meet two centers.
-/

theorem two_direct_tight_four_centers_degree_six_leaf_profile {H L : Type} [DecidableEq H] [DecidableEq L] (C : Finset H) (N : H → Finset L) (a b c d : H) (ac : a ∈ C) (bc : b ∈ C) (cc : c ∈ C) (dc : d ∈ C) (ab : a ≠ b) (cd : c ≠ d) (four : C.card = 4) (rank : ∀ l, (C.filter (fun i => l ∈ N i)).card ≤ 3) (no_private : ∀ l ∈ C.biUnion N, 2 ≤ (C.filter (fun i => l ∈ N i)).card) (tight : 3 * (∑ i ∈ C, (N i).card) + 14 + 1 = 3 * (C.biUnion N).card + 15 * (C.card - 1)) (degree : ∀ v ∈ C, (N v).card + 2 * (if v = a ∨ v = b then 1 else 0) + 2 * (if v = c ∨ v = d then 1 else 0) = 6) : (C.biUnion N).card = 6 ∧ ((C.biUnion N).filter (fun l => (C.filter (fun i => l ∈ N i)).card = 3)).card = 4 ∧ ((C.biUnion N).filter (fun l => (C.filter (fun i => l ∈ N i)).card = 2)).card = 2 := by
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
  have hdouble : (∑ i ∈ C, (N i).card) = ∑ l ∈ C.biUnion N, (C.filter (fun i => l ∈ N i)).card := by
    open Finset in
    have hmaps : Set.MapsTo (fun (p : Σ _ : H, L) => p.2) ↑(C.sigma N) ↑(C.biUnion N) := by
      intro ⟨i, x⟩ hp
      rw [mem_coe, mem_sigma] at hp
      rw [mem_coe, mem_biUnion]
      exact ⟨i, hp.1, hp.2⟩
    have hfib := card_eq_sum_card_fiberwise hmaps
    rw [card_sigma] at hfib
    rw [hfib]
    apply sum_congr rfl
    intro b hb
    exact hfiber b
  have hsum : (∑ v ∈ C, (N v).card) = 16 := by
    open Finset in
    have hdeg : (∑ v ∈ C, ((N v).card + 2 * (if v = a ∨ v = b then 1 else 0) + 2 * (if v = c ∨ v = d then 1 else 0))) = ∑ v ∈ C, 6 :=
      sum_congr rfl degree
    rw [sum_add_distrib, sum_add_distrib] at hdeg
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
    rw [h1, h2] at hdeg
    rw [sum_const, nsmul_eq_mul, four] at hdeg
    omega
  have hcardU : (C.biUnion N).card = 6 := by
    have ht := tight
    rw [hsum, four] at ht
    omega
  refine ⟨hcardU, ?_⟩
  let f := fun l => (C.filter (fun i => l ∈ N i)).card
  have hnot : (C.biUnion N).filter (fun x => ¬ (f x = 3)) = (C.biUnion N).filter (fun x => f x = 2) := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hne⟩
      have hle := no_private x hx
      have hge := rank x
      refine ⟨hx, ?_⟩
      dsimp [f] at *
      omega
    · rintro ⟨hx, heq⟩
      refine ⟨hx, ?_⟩
      dsimp [f] at *
      omega
  have hsplit : (∑ x ∈ (C.biUnion N).filter (fun x => f x = 3), f x) +
                (∑ x ∈ (C.biUnion N).filter (fun x => ¬ (f x = 3)), f x) =
                ∑ x ∈ C.biUnion N, f x :=
    Finset.sum_filter_add_sum_filter_not (C.biUnion N) (fun x => f x = 3) f
  rw [hnot] at hsplit
  have hs3 : (∑ x ∈ (C.biUnion N).filter (fun x => f x = 3), f x) =
             ((C.biUnion N).filter (fun x => f x = 3)).card * 3 := by
    apply Finset.sum_const_nat
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hs2 : (∑ x ∈ (C.biUnion N).filter (fun x => f x = 2), f x) =
             ((C.biUnion N).filter (fun x => f x = 2)).card * 2 := by
    apply Finset.sum_const_nat
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  rw [hs3, hs2] at hsplit
  have hsum_f : (∑ x ∈ C.biUnion N, f x) = 16 := by
    dsimp [f]
    rw [← hdouble, hsum]
  rw [hsum_f] at hsplit
  have htot : ((C.biUnion N).filter (fun x => f x = 3)).card +
              ((C.biUnion N).filter (fun x => ¬ (f x = 3))).card =
              (C.biUnion N).card :=
    Finset.card_filter_add_card_filter_not (fun x => f x = 3)
  rw [hnot, hcardU] at htot
  have hprof : ((C.biUnion N).filter (fun x => f x = 3)).card = 4 ∧
               ((C.biUnion N).filter (fun x => f x = 2)).card = 2 := by
    omega
  exact hprof
