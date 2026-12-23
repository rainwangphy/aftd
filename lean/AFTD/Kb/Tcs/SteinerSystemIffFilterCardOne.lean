import AFTD.Prelude
import AFTD.Kb.Tcs.IsSteinerSystem

/-!
# steiner_system_iff_filter_card_one

Topic: combinatorics   Node: ce95ba1b7347

Provenance: helper lemma. scout/2612-33827-extremal-cover-free-families-as-block-designs.md:232

A family T of k-subsets of an n-element set is a Steiner system S(t, k, n) if and only if every t-element subset S of Fin n is contained in exactly one block of T, that is, (T.filter (S ⊆ ·)).card = 1.
-/

/-- Equivalence of the Steiner system definition and having incidence exactly one for all t-subsets. -/
theorem steiner_system_iff_filter_card_one
    (n t k : ℕ) (T : Finset (Finset (Fin n)))
    (hT_k : ∀ B ∈ T, B.card = k) :
    is_steiner_system t k (T : Set (Finset (Fin n))) ↔
      (∀ S : Finset (Fin n), S.card = t → (T.filter (S ⊆ ·)).card = 1) := by
  constructor
  · intro h S hS
    obtain ⟨B, hB, huniq⟩ := h.2 S hS
    rw [Finset.card_eq_one]
    refine ⟨B, ?_⟩
    ext C
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hCT, hSC⟩
      exact huniq C ⟨by simpa using hCT, hSC⟩
    · rintro rfl
      exact ⟨by simpa using hB.1, hB.2⟩
  · intro h
    refine ⟨?_, ?_⟩
    · intro B hB
      exact hT_k B (by simpa using hB)
    · intro S hS
      have hcard := h S hS
      rw [Finset.card_eq_one] at hcard
      obtain ⟨B, hB⟩ := hcard
      refine ⟨B, ?_, ?_⟩
      · have : B ∈ T.filter (S ⊆ ·) := by
          rw [hB]; simp
        simpa using this
      · intro C hC
        have hCmem : C ∈ T.filter (S ⊆ ·) := by
          rw [Finset.mem_filter]
          exact ⟨by simpa using hC.1, hC.2⟩
        rw [hB] at hCmem
        simpa using hCmem
