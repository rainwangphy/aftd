import AFTD.Prelude

/-!
# bipartite_rectangle_exterior_pair

Topic: graphs   Node: b29e7411bb80

Provenance: helper lemma. Three-pair repair on a chordless discrepancy cycle, OP-3897, arXiv:2612.27174 section 6. Experiments 90893, 90902 and 90904.

In a Boolean array with every row and column half true, take k positive distinct rows x and k distinct columns y, with each selected column true on more than half the selected rows. For any permutation f of the selected row indices there are a selected index l and an unselected column t false at both x(l) and x(f(l)). For every selected column y(p), some unselected row i is true on t and false on y(p).
-/

open Finset in
lemma bipartite_rectangle_exterior_pair_sum_card_filter_eq {α β : Type} [Fintype α] [Fintype β]
    (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    ∑ b : β, (univ.filter (fun a => P a b)).card =
    ∑ a : α, (univ.filter (fun b => P a b)).card := by
  have h1 (b : β) : (univ.filter (fun a => P a b)).card = ∑ a : α, (if P a b then 1 else 0) := by
    have := @sum_boole α ℕ _ (fun a => P a b) _ univ
    simp only [Nat.cast_id] at this
    exact this.symm
  have h2 (a : α) : (univ.filter (fun b => P a b)).card = ∑ b : β, (if P a b then 1 else 0) := by
    have := @sum_boole β ℕ _ (fun b => P a b) _ univ
    simp only [Nat.cast_id] at this
    exact this.symm
  simp_rw [h1, h2]
  exact sum_comm

open Finset in
lemma bipartite_rectangle_exterior_pair_two_mul_sum_cx {m n k : ℕ} (A : Fin m → Fin n → Bool) (x : Fin k ↪ Fin m)
    (hr : ∀ i, 2 * (univ.filter (fun j => A i j = true)).card = n) :
    2 * ∑ j : Fin n, (univ.filter (fun u => A (x u) j = true)).card = k * n := by
  have hs : ∑ j : Fin n, (univ.filter (fun u => A (x u) j = true)).card =
      ∑ u : Fin k, (univ.filter (fun j => A (x u) j = true)).card :=
    bipartite_rectangle_exterior_pair_sum_card_filter_eq (fun (u : Fin k) (j : Fin n) => A (x u) j = true)
  rw [hs, mul_sum]
  simp_rw [hr, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

open Finset in
lemma bipartite_rectangle_exterior_pair_exists_lt_of_sum_eq_mul {n k : ℕ} (g : Fin n → ℕ)
    (hsum : ∑ j : Fin n, g j = k * n) (j0 : Fin n) (hj0 : k < g j0) :
    ∃ t : Fin n, g t < k := by
  by_contra! hge
  have hgt : k * n < ∑ j : Fin n, g j := by
    have h1 : ∑ j : Fin n, k < ∑ j : Fin n, g j := by
      apply Finset.sum_lt_sum
      · intro j _
        exact hge j
      · exact ⟨j0, mem_univ j0, hj0⟩
    simpa [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] using h1
  omega

open Finset in
lemma bipartite_rectangle_exterior_pair_card_filter_false_add {α : Type} [Fintype α] [DecidableEq α] (p : α → Bool) :
    (univ.filter (fun a => p a = true)).card + (univ.filter (fun a => p a = false)).card = Fintype.card α := by
  have : (univ.filter (fun a => p a = true)) ∪ (univ.filter (fun a => p a = false)) = univ := by
    ext a
    simp only [mem_union, mem_filter, mem_univ, true_and]
    cases p a <;> simp
  have hdisj : Disjoint (univ.filter (fun a => p a = true)) (univ.filter (fun a => p a = false)) := by
    rw [disjoint_filter]
    intro a _ h1 h2
    simp [h1] at h2
  rw [← card_union_of_disjoint hdisj, this, card_univ]

open Finset in
lemma bipartite_rectangle_exterior_pair_exists_perm_pair {k : ℕ} (f : Equiv.Perm (Fin k)) (S : Finset (Fin k))
    (hS : k < 2 * S.card) :
    ∃ l, l ∈ S ∧ f l ∈ S := by
  have h_le : (S ∪ S.map f.toEmbedding).card ≤ k := by
    have := subset_univ (S ∪ S.map f.toEmbedding)
    have hc := card_le_card this
    rwa [card_univ, Fintype.card_fin] at hc
  have h_union : (S ∪ S.map f.toEmbedding).card + (S ∩ S.map f.toEmbedding).card =
      S.card + (S.map f.toEmbedding).card := card_union_add_card_inter S (S.map f.toEmbedding)
  rw [card_map] at h_union
  have h_pos : 0 < (S ∩ S.map f.toEmbedding).card := by omega
  have h_ne : (S ∩ S.map f.toEmbedding).Nonempty := card_pos.mp h_pos
  rcases h_ne with ⟨v, hv⟩
  rw [mem_inter, mem_map] at hv
  rcases hv with ⟨hvS, l, hlS, hfl⟩
  exact ⟨l, hlS, hfl.symm ▸ hvS⟩

open Finset in
lemma bipartite_rectangle_exterior_pair_exists_exterior_row {m k : ℕ} (A : Fin m → Bool) (B : Fin m → Bool)
    (x : Fin k ↪ Fin m)
    (h_tot : (univ.filter (fun i => A i = true)).card = (univ.filter (fun i => B i = true)).card)
    (h_in : (univ.filter (fun u => A (x u) = true)).card < (univ.filter (fun u => B (x u) = true)).card) :
    ∃ i, i ∉ Set.range x ∧ A i = true ∧ B i = false := by
  have h_bij (P : Fin m → Bool) :
      (univ.filter (fun i => i ∈ Set.range x ∧ P i = true)).card =
      (univ.filter (fun u => P (x u) = true)).card := by
    have heq : (univ.filter (fun u => P (x u) = true)).map x =
        univ.filter (fun i => i ∈ Set.range x ∧ P i = true) := by
      ext i
      simp only [mem_map, mem_filter, mem_univ, true_and, Set.mem_range]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, rfl⟩, hu⟩
      · rintro ⟨⟨u, rfl⟩, hu⟩; exact ⟨u, hu, rfl⟩
    rw [← heq, card_map]

  have h_split (P : Fin m → Bool) :
      (univ.filter (fun i => i ∈ Set.range x ∧ P i = true)).card +
      (univ.filter (fun i => i ∉ Set.range x ∧ P i = true)).card =
      (univ.filter (fun i => P i = true)).card := by
    have h_disj : Disjoint (univ.filter (fun i => i ∈ Set.range x ∧ P i = true))
        (univ.filter (fun i => i ∉ Set.range x ∧ P i = true)) := by
      rw [disjoint_filter]
      intro y _ h1 h2
      exact h2.1 h1.1
    have h_union : (univ.filter (fun i => i ∈ Set.range x ∧ P i = true)) ∪
        (univ.filter (fun i => i ∉ Set.range x ∧ P i = true)) =
        univ.filter (fun i => P i = true) := by
      ext i
      simp only [mem_union, mem_filter, mem_univ, true_and]
      tauto
    rw [← card_union_of_disjoint h_disj, h_union]

  have h_out : (univ.filter (fun i => i ∉ Set.range x ∧ B i = true)).card <
      (univ.filter (fun i => i ∉ Set.range x ∧ A i = true)).card := by
    have hA := h_split A
    have hB := h_split B
    rw [h_bij A] at hA
    rw [h_bij B] at hB
    omega

  set S := univ.filter (fun i => i ∉ Set.range x ∧ A i = true)
  set T := univ.filter (fun i => i ∉ Set.range x ∧ B i = true)
  by_contra! h_all
  have h_sub : S ⊆ T := by
    intro i hi
    rw [mem_filter] at hi ⊢
    refine ⟨hi.1, hi.2.1, ?_⟩
    have := h_all i hi.2.1 hi.2.2
    cases hb : B i
    · contradiction
    · rfl
  have := card_le_card h_sub
  omega

theorem bipartite_rectangle_exterior_pair {m n k : ℕ} (hk : 0 < k)
    (A : Fin m → Fin n → Bool) (x : Fin k ↪ Fin m) (y : Fin k ↪ Fin n)
    (f : Equiv.Perm (Fin k))
    (hr : ∀ i, 2 * (Finset.univ.filter (fun j => A i j = true)).card = n)
    (hc : ∀ j, 2 * (Finset.univ.filter (fun i => A i j = true)).card = m)
    (heavy : ∀ p, k < 2 * (Finset.univ.filter (fun u => A (x u) (y p) = true)).card) :
    ∃ (l : Fin k) (t : Fin n), t ∉ Set.range y ∧
      A (x l) t = false ∧ A (x (f l)) t = false ∧
      ∀ p, ∃ i, i ∉ Set.range x ∧ A i t = true ∧ A i (y p) = false := by
  set cx : Fin n → ℕ := fun j => (Finset.univ.filter (fun u => A (x u) j = true)).card
  have h_sum_cx : ∑ j : Fin n, 2 * cx j = k * n := by
    rw [← Finset.mul_sum]
    exact bipartite_rectangle_exterior_pair_two_mul_sum_cx A x hr
  let p0 : Fin k := ⟨0, hk⟩
  have hj0 : k < 2 * cx (y p0) := heavy p0
  obtain ⟨t, ht⟩ := bipartite_rectangle_exterior_pair_exists_lt_of_sum_eq_mul (fun j => 2 * cx j) h_sum_cx (y p0) hj0
  have ht_not_y : t ∉ Set.range y := by
    rintro ⟨p, rfl⟩
    have hp := heavy p
    dsimp [cx] at ht
    omega
  set S := Finset.univ.filter (fun u => A (x u) t = false)
  have h_card_S : (Finset.univ.filter (fun u => A (x u) t = true)).card + S.card = k := by
    have h := bipartite_rectangle_exterior_pair_card_filter_false_add (fun (u : Fin k) => A (x u) t)
    rwa [Fintype.card_fin] at h
  have h_S_heavy : k < 2 * S.card := by
    dsimp [cx] at ht
    omega
  obtain ⟨l, hl1, hl2⟩ := bipartite_rectangle_exterior_pair_exists_perm_pair f S h_S_heavy
  rw [Finset.mem_filter] at hl1 hl2
  refine ⟨l, t, ht_not_y, hl1.2, hl2.2, ?_⟩
  intro p
  have h_tot : (Finset.univ.filter (fun i => A i t = true)).card =
      (Finset.univ.filter (fun i => A i (y p) = true)).card := by
    have h1 := hc t
    have h2 := hc (y p)
    omega
  have h_in : (Finset.univ.filter (fun u => A (x u) t = true)).card <
      (Finset.univ.filter (fun u => A (x u) (y p) = true)).card := by
    have hp := heavy p
    dsimp [cx] at ht
    omega
  exact bipartite_rectangle_exterior_pair_exists_exterior_row (fun i => A i t) (fun i => A i (y p)) x h_tot h_in
