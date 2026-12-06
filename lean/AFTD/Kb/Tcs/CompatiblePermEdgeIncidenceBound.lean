import AFTD.Prelude
import AFTD.Kb.Tcs.CompatiblePermNeighborsPairInjOn
import AFTD.Kb.Tcs.IsCompatiblePermSet
import AFTD.Kb.Tcs.PathNeighbors

/-!
# compatible_perm_edge_incidence_bound

Topic: combinatorics   Node: 04b8e8736470

Provenance: formalization of a published result. Source: arXiv:2611.40762 Proposition 5.5

For every odd integer n ≥ 5, distinct vertices a and b in Fin n, and any pairwise compatible set S of permutations of Fin n satisfying is_compatible_perm_set S, the number of permutations in S whose Hamiltonian paths contain edge {a, b}, given by (Finset.filter (fun π => a ∈ path_neighbors π b) S).card, is at most (n - 1) * (n - 2).
-/

def compatible_perm_edge_incidence_bound_other_neighbor_a (n : ℕ) (π : Equiv.Perm (Fin n)) (a b : Fin n) : Option (Fin n) :=
  let k := (π.symm a).val
  let j := (π.symm b).val
  if j = k + 1 then
    if hk : k = 0 then none
    else some (π ⟨k - 1, by have := (π.symm a).isLt; omega⟩)
  else if k = j + 1 then
    if hk : k + 1 = n then none
    else some (π ⟨k + 1, by have := (π.symm a).isLt; omega⟩)
  else none

def compatible_perm_edge_incidence_bound_reconstruct_neighbors {n : ℕ} (b : Fin n) (o : Option (Fin n)) : Finset (Fin n) :=
  match o with
  | none => {b}
  | some u => {b, u}

theorem compatible_perm_edge_incidence_bound_reconstruct_eq (n : ℕ) (π : Equiv.Perm (Fin n)) (a b : Fin n) (hab : a ≠ b)
    (h_edge : a ∈ path_neighbors π b) :
    path_neighbors π a = compatible_perm_edge_incidence_bound_reconstruct_neighbors b (compatible_perm_edge_incidence_bound_other_neighbor_a n π a b) := by
  have h_edge' : (π.symm a).val + 1 = (π.symm b).val ∨ (π.symm b).val + 1 = (π.symm a).val := by
    simpa [path_neighbors] using h_edge
  ext u
  simp only [path_neighbors, Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp [compatible_perm_edge_incidence_bound_other_neighbor_a, compatible_perm_edge_incidence_bound_reconstruct_neighbors]
  rcases h_edge' with h1 | h2
  · rw [if_pos h1.symm]
    split_ifs with hk
    · simp only [Finset.mem_singleton]
      constructor
      · intro hu
        rcases hu with hu | hu
        · omega
        · apply π.symm.injective
          ext
          omega
      · rintro rfl
        omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hu
        rcases hu with hu | hu
        · right
          have ht : π.symm u = ⟨(π.symm a).val - 1, by have := (π.symm a).isLt; omega⟩ := by
            ext
            change (π.symm u).val = (π.symm a).val - 1
            omega
          rw [← ht, Equiv.apply_symm_apply]
        · left
          apply π.symm.injective
          ext
          omega
      · rintro (rfl | rfl)
        · omega
        · left
          have : π.symm (π ⟨(π.symm a).val - 1, by have := (π.symm a).isLt; omega⟩) =
              ⟨(π.symm a).val - 1, by have := (π.symm a).isLt; omega⟩ := Equiv.symm_apply_apply π _
          rw [this]
          change (π.symm a).val - 1 + 1 = (π.symm a).val
          omega
  · rw [if_neg (by omega), if_pos (by omega)]
    split_ifs with hk
    · simp only [Finset.mem_singleton]
      constructor
      · intro hu
        rcases hu with hu | hu
        · apply π.symm.injective
          ext
          omega
        · omega
      · rintro rfl
        omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hu
        rcases hu with hu | hu
        · left
          apply π.symm.injective
          ext
          omega
        · right
          have ht : π.symm u = ⟨(π.symm a).val + 1, by have := (π.symm a).isLt; omega⟩ := by
            ext
            change (π.symm u).val = (π.symm a).val + 1
            omega
          rw [← ht, Equiv.apply_symm_apply]
      · rintro (rfl | rfl)
        · omega
        · right
          have : π.symm (π ⟨(π.symm a).val + 1, by have := (π.symm a).isLt; omega⟩) =
              ⟨(π.symm a).val + 1, by have := (π.symm a).isLt; omega⟩ := Equiv.symm_apply_apply π _
          rw [this]

theorem compatible_perm_edge_incidence_bound_reconstruct_b_eq (n : ℕ) (π : Equiv.Perm (Fin n)) (a b : Fin n) (hab : a ≠ b)
    (h_edge : a ∈ path_neighbors π b) :
    path_neighbors π b = compatible_perm_edge_incidence_bound_reconstruct_neighbors a (compatible_perm_edge_incidence_bound_other_neighbor_a n π b a) := by
  have h_edge_ba : b ∈ path_neighbors π a := by
    simpa [path_neighbors, or_comm] using h_edge
  exact compatible_perm_edge_incidence_bound_reconstruct_eq n π b a hab.symm h_edge_ba

theorem compatible_perm_edge_incidence_bound_other_neighbor_mem_s (n : ℕ) (π : Equiv.Perm (Fin n)) (a b : Fin n) :
    compatible_perm_edge_incidence_bound_other_neighbor_a n π a b ∈ (Finset.univ \ {some a, some b} : Finset (Option (Fin n))) := by
  dsimp [compatible_perm_edge_incidence_bound_other_neighbor_a]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
  split_ifs with h1 hk1 h2 hk2
  · simp
  · constructor
    · intro h
      injection h with h'
      have := congr_arg π.symm h'
      simp only [Equiv.symm_apply_apply] at this
      have hval := congr_arg Fin.val this
      dsimp at hval
      omega
    · intro h
      injection h with h'
      have := congr_arg π.symm h'
      simp only [Equiv.symm_apply_apply] at this
      have hval := congr_arg Fin.val this
      dsimp at hval
      omega
  · simp
  · constructor
    · intro h
      injection h with h'
      have := congr_arg π.symm h'
      simp only [Equiv.symm_apply_apply] at this
      have hval := congr_arg Fin.val this
      dsimp at hval
      omega
    · intro h
      injection h with h'
      have := congr_arg π.symm h'
      simp only [Equiv.symm_apply_apply] at this
      have hval := congr_arg Fin.val this
      dsimp at hval
      omega
  · simp

theorem compatible_perm_edge_incidence_bound_other_neighbor_ne (n : ℕ) (hn : 5 ≤ n) (π : Equiv.Perm (Fin n)) (a b : Fin n)
    (h_edge : a ∈ path_neighbors π b) :
    compatible_perm_edge_incidence_bound_other_neighbor_a n π a b ≠ compatible_perm_edge_incidence_bound_other_neighbor_a n π b a := by
  have ha_lt := (π.symm a).isLt
  have hb_lt := (π.symm b).isLt
  have h_edge' : (π.symm a).val + 1 = (π.symm b).val ∨ (π.symm b).val + 1 = (π.symm a).val := by
    simpa [path_neighbors] using h_edge
  dsimp [compatible_perm_edge_incidence_bound_other_neighbor_a]
  intro h_eq
  split_ifs at h_eq <;> try omega
  · injection h_eq with h'
    have := congr_arg π.symm h'
    simp only [Equiv.symm_apply_apply] at this
    have hval := congr_arg Fin.val this
    dsimp at hval
    omega
  · injection h_eq with h'
    have := congr_arg π.symm h'
    simp only [Equiv.symm_apply_apply] at this
    have hval := congr_arg Fin.val this
    dsimp at hval
    omega

/-- For distinct vertices a, b in odd dimension n >= 5, at most (n-1)(n-2) permutations in a compatible set contain edge {a,b}. -/
theorem compatible_perm_edge_incidence_bound (n : ℕ) (hn_odd : Odd n) (hn : 5 ≤ n)
    (a b : Fin n) (hab : a ≠ b) (S : Finset (Equiv.Perm (Fin n))) (hS : is_compatible_perm_set S) :
    (Finset.filter (fun π => a ∈ path_neighbors π b) S).card ≤ (n - 1) * (n - 2) := by
  let S' := Finset.filter (fun π => a ∈ path_neighbors π b) S
  let s : Finset (Option (Fin n)) := Finset.univ \ {some a, some b}
  have h_some_ne : (some a : Option (Fin n)) ≠ some b := by simp [hab]
  have h_pair : ({some a, some b} : Finset (Option (Fin n))).card = 2 :=
    Finset.card_pair h_some_ne
  have h_sub : ({some a, some b} : Finset (Option (Fin n))) ⊆ Finset.univ := Finset.subset_univ _
  have h_card_univ : (Finset.univ : Finset (Option (Fin n))).card = n + 1 := by simp
  have hs : s.card = n - 1 := by
    dsimp [s]
    rw [Finset.card_sdiff_of_subset h_sub, h_card_univ, h_pair]
    omega
  have h_target_card : s.offDiag.card = (n - 1) * (n - 2) := by
    rw [Finset.offDiag_card, ← Nat.mul_sub_one, hs]
    congr 1
  let f : Equiv.Perm (Fin n) → Option (Fin n) × Option (Fin n) :=
    fun π => (compatible_perm_edge_incidence_bound_other_neighbor_a n π a b,
              compatible_perm_edge_incidence_bound_other_neighbor_a n π b a)
  have h_maps : Set.MapsTo f (S' : Set (Equiv.Perm (Fin n))) (s.offDiag : Set (Option (Fin n) × Option (Fin n))) := by
    intro π hπ
    rw [Finset.mem_coe, Finset.mem_filter] at hπ
    rw [Finset.mem_coe, Finset.mem_offDiag]
    refine ⟨compatible_perm_edge_incidence_bound_other_neighbor_mem_s n π a b, ?_,
            compatible_perm_edge_incidence_bound_other_neighbor_ne n hn π a b hπ.2⟩
    have h_mem_ba := compatible_perm_edge_incidence_bound_other_neighbor_mem_s n π b a
    have h_symm : (Finset.univ \ {some b, some a} : Finset (Option (Fin n))) = s := by
      dsimp [s]
      congr 1
      exact Finset.pair_comm (some b) (some a)
    rwa [h_symm] at h_mem_ba
  have h_inj : Set.InjOn f (S' : Set (Equiv.Perm (Fin n))) := by
    intro π₁ hπ₁ π₂ hπ₂ h_eq
    rw [Finset.mem_coe, Finset.mem_filter] at hπ₁ hπ₂
    have h_orig_inj := compatible_perm_neighbors_pair_injOn n hn_odd hn a b hab S hS
    apply h_orig_inj hπ₁.1 hπ₂.1
    dsimp only
    have h1 : compatible_perm_edge_incidence_bound_other_neighbor_a n π₁ a b =
              compatible_perm_edge_incidence_bound_other_neighbor_a n π₂ a b := (Prod.mk.injEq ..).mp h_eq |>.1
    have h2 : compatible_perm_edge_incidence_bound_other_neighbor_a n π₁ b a =
              compatible_perm_edge_incidence_bound_other_neighbor_a n π₂ b a := (Prod.mk.injEq ..).mp h_eq |>.2
    have ha₁ := compatible_perm_edge_incidence_bound_reconstruct_eq n π₁ a b hab hπ₁.2
    have ha₂ := compatible_perm_edge_incidence_bound_reconstruct_eq n π₂ a b hab hπ₂.2
    have hb₁ := compatible_perm_edge_incidence_bound_reconstruct_b_eq n π₁ a b hab hπ₁.2
    have hb₂ := compatible_perm_edge_incidence_bound_reconstruct_b_eq n π₂ a b hab hπ₂.2
    apply Prod.ext
    · rw [ha₁, ha₂, h1]
    · rw [hb₁, hb₂, h2]
  have h_card_le := Finset.card_le_card_of_injOn f h_maps h_inj
  rw [h_target_card] at h_card_le
  exact h_card_le
