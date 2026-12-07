import AFTD.Prelude
import AFTD.Kb.Tcs.IteratedPathwidthLe

/-!
# iterated_pathwidth_le_top

Topic: graphs   Node: 40cb7c0357b9

Provenance: helper lemma. arXiv:2612.04784 Section 1.1

Sanity lemma: every finite complete graph has iterated pathwidth at most its vertex count; that is, iterated_pathwidth_le (⊤ : SimpleGraph V) (Fintype.card V) Finset.univ.
-/

/-- Sanity lemma: every finite complete graph has iterated pathwidth at most its vertex count. -/
theorem iterated_pathwidth_le_top {V : Type*} [Fintype V] :
    iterated_pathwidth_le (⊤ : SimpleGraph V) (Fintype.card V) Finset.univ := by
  cases h : Fintype.card V with
  | zero =>
    rw [iterated_pathwidth_le.eq_1]
    refine ⟨?_, ?_⟩
    · intro a _ b _ hab; exact hab
    · simp [h]
  | succ k =>
    rw [iterated_pathwidth_le.eq_2]
    refine Or.inl ⟨?_, ?_⟩
    · intro a _ b _ hab; exact hab
    · simp [h]
