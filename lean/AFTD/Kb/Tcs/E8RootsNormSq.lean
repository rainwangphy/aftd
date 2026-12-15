import AFTD.Prelude
import AFTD.Kb.Tcs.E8Roots
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# e8_roots_norm_sq

Topic: combinatorics   Node: b917973d9f99

Provenance: formalization of a published result. Source: arXiv:2612.17520, Section 4.4

Every root in the E8 root system has squared Euclidean norm equal to 2.
-/

/-- Every root of E₈ has squared Euclidean norm equal to 2. -/
theorem e8_roots_norm_sq (v : EuclideanSpace ℝ (Fin 8)) (hv : v ∈ e8_roots) : ‖v‖ ^ 2 = 2 := by
  classical
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  unfold e8_roots at hv
  rw [Finset.mem_union] at hv
  rcases hv with h1 | h2
  · rw [Finset.mem_image] at h1
    rcases h1 with ⟨⟨⟨i, j⟩, ⟨s1, s2⟩⟩, hp, rfl⟩
    rw [Finset.mem_product, Finset.mem_filter] at hp
    rcases hp with ⟨⟨-, hij⟩, hs⟩
    change ∑ k : Fin 8, ((fun k => if k = i then s1 else if k = j then s2 else 0) k) ^ 2 = 2
    have hs_vals : s1 ^ 2 = 1 ∧ s2 ^ 2 = 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (constructor <;> ring)
    have hij_ne : i ≠ j := ne_of_lt hij
    have hs_sub : ({i, j} : Finset (Fin 8)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hs_sub]
    · rw [Finset.sum_pair hij_ne]
      simp [hij_ne.symm, hs_vals.1, hs_vals.2]
      norm_num
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2]
  · rw [Finset.mem_image] at h2
    rcases h2 with ⟨f, hf, rfl⟩
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hf
    rcases hf with ⟨hf, -⟩
    change ∑ k : Fin 8, (f k) ^ 2 = 2
    have hsq : ∀ i : Fin 8, (f i) ^ 2 = (1 : ℝ) / 4 := by
      intro i
      have hi := hf i
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with h | h
      · rw [h]; ring
      · rw [h]; ring
    simp_rw [hsq]
    simp [Finset.sum_const, Fintype.card_fin]
    norm_num
