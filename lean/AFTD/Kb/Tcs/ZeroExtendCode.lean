import AFTD.Prelude

/-!
# zero_extend_code

Topic: information   Node: 8035aacfaec3

Provenance: formalization of a published result. Source: arXiv:2612.46678, Section 1.1

For any field $F$ and any $F$-submodule $C$ of $\mathrm{Fin}\,n \to F$, the zero-extended code is the submodule of $\mathrm{Fin}\,(n+1) \to F$ consisting of all vectors obtained by appending $0$ to a codeword of $C$.
-/

/-- The linear code obtained by appending a zero coordinate to each codeword of C. -/
def zero_extend_code {n : ℕ} {F : Type*} [Field F] (C : Submodule F (Fin n → F)) :
    Submodule F (Fin (n + 1) → F) where
  carrier := { v | ∃ u ∈ C, v = Fin.snoc u 0 }
  zero_mem' := ⟨0, C.zero_mem, by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp⟩
  add_mem' := by
    rintro a b ⟨ua, hua, rfl⟩ ⟨ub, hub, rfl⟩
    refine ⟨ua + ub, C.add_mem hua hub, ?_⟩
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  smul_mem' := by
    rintro c a ⟨ua, hua, rfl⟩
    refine ⟨c • ua, C.smul_mem c hua, ?_⟩
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
