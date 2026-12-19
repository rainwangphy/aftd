import AFTD.Prelude
import AFTD.Kb.Tcs.PairCoveringNumber

/-!
# pair_covering_number_self_eq

Topic: combinatorics   Node: 6d6da39dd0c6

Provenance: helper lemma. arXiv:2612.28217 Infinitely many drops in the mediation number

For every integer n ≥ 2, the pair covering number C(n, n, 2) equals 1.
-/

/-- The pair covering number C(n, n, 2) equals 1 for any n ≥ 2. -/
theorem pair_covering_number_self_eq (n : ℕ) (hn : 2 ≤ n) : pair_covering_number n n = 1 := by
  dsimp [pair_covering_number]
  have h1_mem : 1 ∈ { b : ℕ | ∃ B : Finset (Finset (Fin n)), (∀ s ∈ B, s.card = n) ∧
      (∀ u v : Fin n, u ≠ v → ∃ block ∈ B, u ∈ block ∧ v ∈ block) ∧ B.card = b } := by
    dsimp
    refine ⟨{Finset.univ}, ?_, ?_, ?_⟩
    · intro s hs
      rw [Finset.mem_singleton] at hs
      rw [hs, Finset.card_univ, Fintype.card_fin]
    · intro u v _
      exact ⟨Finset.univ, Finset.mem_singleton_self _, Finset.mem_univ _, Finset.mem_univ _⟩
    · exact Finset.card_singleton _
  have h_nonempty : { b : ℕ | ∃ B : Finset (Finset (Fin n)), (∀ s ∈ B, s.card = n) ∧
      (∀ u v : Fin n, u ≠ v → ∃ block ∈ B, u ∈ block ∧ v ∈ block) ∧ B.card = b }.Nonempty := ⟨1, h1_mem⟩
  have h_ge_one : ∀ b ∈ { b : ℕ | ∃ B : Finset (Finset (Fin n)), (∀ s ∈ B, s.card = n) ∧
      (∀ u v : Fin n, u ≠ v → ∃ block ∈ B, u ∈ block ∧ v ∈ block) ∧ B.card = b }, 1 ≤ b := by
    intro b hb
    rcases hb with ⟨B, -, hcov, rfl⟩
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h
      have h' : (⟨0, by omega⟩ : Fin n).1 = (⟨1, by omega⟩ : Fin n).1 := congrArg Fin.val h
      change 0 = 1 at h'
      omega
    rcases hcov ⟨0, by omega⟩ ⟨1, by omega⟩ hne with ⟨block, hblock, -, -⟩
    have : B.Nonempty := ⟨block, hblock⟩
    exact Finset.Nonempty.card_pos this
  apply le_antisymm
  · exact Nat.sInf_le h1_mem
  · exact le_csInf h_nonempty h_ge_one
