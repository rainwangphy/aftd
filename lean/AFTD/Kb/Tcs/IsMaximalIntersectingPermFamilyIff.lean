import AFTD.Prelude
import AFTD.Kb.Tcs.IsMaximalIntersectingPermFamily
import AFTD.Kb.Tcs.PermAgreementClosure

/-!
# is_maximal_intersecting_perm_family_iff

Topic: combinatorics   Node: 3de5c0b5e2f3

Provenance: helper lemma. arXiv:1408.2559

For any finite set F of permutations of Fin n, is_maximal_intersecting_perm_family F holds if and only if both: (1) for all σ ∈ F and τ ∈ F, there exists i : Fin n such that σ(i) = τ(i), and (2) for every permutation σ of Fin n, if σ intersects every π ∈ F (there exists i with σ(i) = π(i)), then σ ∈ F.
-/

/-- A family F is inclusion-maximal pairwise intersecting iff it is pairwise intersecting and contains every permutation intersecting all members of F. -/
theorem is_maximal_intersecting_perm_family_iff {n : ℕ} (F : Finset (Equiv.Perm (Fin n))) : is_maximal_intersecting_perm_family F ↔ (∀ σ ∈ F, ∀ τ ∈ F, ∃ i : Fin n, σ i = τ i) ∧ (∀ σ : Equiv.Perm (Fin n), (∀ π ∈ F, ∃ i : Fin n, σ i = π i) → σ ∈ F) := by
  unfold is_maximal_intersecting_perm_family perm_agreement_closure
  simp [Finset.ext_iff]
  constructor
  · intro h
    constructor
    · intro σ hσ τ hτ
      exact (h σ).mpr hσ τ hτ
    · intro σ hσ
      exact (h σ).mp hσ
  · intro h σ
    constructor
    · intro hσ
      exact h.2 σ hσ
    · intro hσ τ hτ
      exact h.1 σ hσ τ hτ
