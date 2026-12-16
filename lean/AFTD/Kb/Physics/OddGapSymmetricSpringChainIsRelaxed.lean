import AFTD.Prelude
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.Physics.IsRelaxedSpringChain

/-!
# odd_gap_symmetric_spring_chain_is_relaxed

Topic: classical_mechanics   Node: 2bc0cb4c8a4a

Provenance: helper lemma. knowledgebase, OP-3735

Every reflection-symmetric spring chain of n+1 masses and n springs with odd frequency gaps at most D satisfies the conditions of a relaxed spring chain.
-/

/-- Every odd-gap symmetric spring chain is a relaxed spring chain. -/
theorem odd_gap_symmetric_spring_chain_is_relaxed (n D : ℕ) (m : Fin (n + 1) → ℝ) (k : Fin n → ℝ)
    (h : is_odd_gap_symmetric_spring_chain n D m k) :
    is_relaxed_spring_chain n D m k := by
  rcases h with ⟨hm, hk, _, _, ω, hω0, hdet, hgap⟩
  refine ⟨hm, hk, ω, hω0, hdet, ?_, ?_⟩
  · intro j
    rcases hgap j with ⟨t, ⟨k_t, rfl⟩, _, ht⟩
    rw [ht]
    push_cast
    linarith
  · intro j
    refine Fin.induction ?_ ?_ j
    · simp [hω0]
    · intro i ih
      rcases hgap i with ⟨t, _, htD, ht⟩
      have htD_real : (t : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr htD
      have h_succ : ((i.succ : Fin (n + 1)) : ℝ) = ((i.castSucc : Fin (n + 1)) : ℝ) + 1 := by simp
      rw [h_succ]
      linarith
