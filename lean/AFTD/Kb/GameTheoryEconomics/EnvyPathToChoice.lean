import AFTD.Prelude

/-!
# envy_path_to_choice

Topic: fair_division   Node: e4ef4237553d

Provenance: helper lemma. OP-4721, IN-3658. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Finite directed envy paths, compare arXiv:2102.10654 Section 3.

If a directed graph on n vertices has no permutation moving each vertex along an outgoing edge or fixing it with at least one edge used, then for each target i there is a permutation sending i to a source while every other vertex stays put or follows an edge.
-/

theorem envy_path_to_choice {n : ℕ} (E : Fin n → Fin n → Prop) (i : Fin n)
    (cycle : ¬ ∃ π : Equiv.Perm (Fin n), (∀ a, π a = a ∨ E a (π a)) ∧ ∃ a, E a (π a)) :
    ∃ π : Equiv.Perm (Fin n), (∀ a, a ≠ i → π a = a ∨ E a (π a)) ∧ ∀ j, ¬ E j (π i) := by
  classical
  -- Keep a rotation for every suffix of the path, all with the same start s.
  let paths (S : Finset (Fin n)) := i ∈ S ∧ ∃ s : Fin n, ∀ j ∈ S,
    ∃ π : Equiv.Perm (Fin n), π j = s ∧ (∀ a, a ∉ S → π a = a) ∧
      (∀ a, a ≠ j → π a = a ∨ E a (π a))
  have init : paths {i} := by
    refine ⟨Finset.mem_singleton_self i, i, ?_⟩
    intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    exact ⟨Equiv.refl _, rfl, fun _ _ => rfl, fun _ _ => Or.inl rfl⟩
  let family := Finset.univ.filter paths
  have hn : family.Nonempty := ⟨{i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, init⟩⟩
  obtain ⟨S, hs, best⟩ := family.exists_max_image Finset.card hn
  obtain ⟨hi, s, hp⟩ := (Finset.mem_filter.mp hs).2
  obtain ⟨π, hπ, _, good⟩ := hp i hi
  refine ⟨π, good, ?_⟩
  rw [hπ]
  intro k hk
  -- A predecessor already in S closes a forbidden cycle.
  have fresh : k ∉ S := by
    intro mem
    obtain ⟨σ, hσ, _, step⟩ := hp k mem
    have edge : E k (σ k) := by rwa [hσ]
    refine cycle ⟨σ, ?_, k, edge⟩
    intro a
    by_cases e : a = k
    · subst a
      exact Or.inr edge
    · exact step a e
  -- Otherwise extend every stored rotation by this predecessor.
  have bigger : paths (insert k S) := by
    refine ⟨Finset.mem_insert_of_mem hi, k, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | old
    · exact ⟨Equiv.refl _, rfl, fun _ _ => rfl, fun _ _ => Or.inl rfl⟩
    obtain ⟨σ, hσ, fixed, step⟩ := hp j old
    refine ⟨(Equiv.swap j k).trans σ, ?_, ?_, ?_⟩
    · rw [Equiv.trans_apply, Equiv.swap_apply_left, fixed k fresh]
    · intro a ha
      have nk : a ≠ k := fun eq => ha (eq ▸ Finset.mem_insert_self k S)
      have out : a ∉ S := fun h => ha (Finset.mem_insert_of_mem h)
      have nj : a ≠ j := fun eq => out (eq ▸ old)
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne nj nk, fixed a out]
    · intro a nj
      by_cases nk : a = k
      · subst a
        right
        rwa [Equiv.trans_apply, Equiv.swap_apply_right, hσ]
      · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne nj nk]
        exact step a nj
  have le := best (insert k S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, bigger⟩)
  rw [Finset.card_insert_of_notMem fresh] at le
  exact Nat.not_succ_le_self _ le
