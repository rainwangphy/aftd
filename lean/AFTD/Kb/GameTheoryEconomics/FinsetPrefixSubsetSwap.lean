import AFTD.Prelude

/-!
# finset_prefix_subset_swap

Topic: social_choice   Node: f5fe192a4e4f

Provenance: helper lemma. arXiv:2612.13647 Proof of Theorem 3.1 and Corollary 3.2

Let C be a type with decidable equality and c : Fin k → C a sequence of candidates. If a finite set W' contains the prefix elements c i for all i < j, and x is not equal to any c i for i ≤ j, then the swapped set (W' ∪ {c j}) \ {x} contains all prefix elements c i for all i ≤ j.
-/

/-- Swapping candidate c(j) into a set containing the prefix c(i) for all i < j while removing x not in {c(0), ..., c(j)} preserves the full prefix up to index j. -/
theorem finset_prefix_subset_swap
    {C : Type*} [DecidableEq C] {k : ℕ} (c : Fin k → C) (j : Fin k)
    (W' : Finset C) (x : C)
    (h_prefix : ∀ i < j, c i ∈ W')
    (hx : ∀ i ≤ j, x ≠ c i) :
    ∀ i ≤ j, c i ∈ (W' ∪ {c j}) \ {x} := by
  intro i hi
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
  refine ⟨?_, (hx i hi).symm⟩
  rcases lt_or_eq_of_le hi with hlt | heq
  · left
    exact h_prefix i hlt
  · right
    rw [heq]
