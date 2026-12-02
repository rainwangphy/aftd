import AFTD.Prelude
import AFTD.Kb.Tcs.PairwiseIncomparable

/-!
# not_pairwise_incomparable_of_common_mem

Topic: combinatorics   Node: fc62b3009a7e

Provenance: helper lemma. folklore

For any natural number k ≥ 2, type α, family 𝒜 : Fin k → Finset (Finset α), and finset A : Finset α, if A belongs to both 𝒜 0 and 𝒜 1, then pairwise_incomparable k 𝒜 is false.
-/

/-- Two distinct families sharing a set cannot be pairwise incomparable. -/
lemma not_pairwise_incomparable_of_common_mem {k : ℕ} (hk : 2 ≤ k) {α : Type*}
    (𝒜 : Fin k → Finset (Finset α)) (A : Finset α)
    (h0 : A ∈ 𝒜 ⟨0, by omega⟩) (h1 : A ∈ 𝒜 ⟨1, by omega⟩) :
    ¬ pairwise_incomparable k 𝒜 := by
  intro h
  have hne : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by
    intro hh
    have hval := congrArg Fin.val hh
    simp at hval
  have hsub := (h ⟨0, by omega⟩ ⟨1, by omega⟩ hne A h0 A h1).1
  exact hsub (Finset.Subset.refl A)
