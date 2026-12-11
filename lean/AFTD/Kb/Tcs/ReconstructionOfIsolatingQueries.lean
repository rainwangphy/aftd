import AFTD.Prelude
import AFTD.Kb.Tcs.IsNearestNeighborOracle

/-!
# reconstruction_of_isolating_queries

Topic: learning   Node: 773d92598119

Provenance: helper lemma. arXiv:2612.13902, Theorem 3.5 proof step 3

Let H be a finite subset of {0,1}^d. If a query sequence Q has the property that for every y in H, some query in Q is strictly closer in Hamming distance to y than to any other point of H, then for every nearest-neighbor oracle O for H, the set of responses O(Q) equals H.
-/

/-- If every point in H is the unique nearest neighbor to some query in Q, any nearest-neighbor oracle reconstructs H. -/
theorem reconstruction_of_isolating_queries {d s : ℕ} {H : Finset (Fin d → Bool)}
    {Q : Fin s → Fin d → Bool}
    (h_iso : ∀ y ∈ H, ∃ i : Fin s, ∀ x ∈ H, x ≠ y → hammingDist (Q i) y < hammingDist (Q i) x)
    {O : (Fin d → Bool) → (Fin d → Bool)} (hO : is_nearest_neighbor_oracle H O) :
    Finset.image (O ∘ Q) Finset.univ = H := by
  apply Finset.Subset.antisymm
  · intro z hz
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hz
    obtain ⟨i, rfl⟩ := hz
    exact (hO (Q i)).1
  · intro y hy
    obtain ⟨i, hi⟩ := h_iso y hy
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨i, ?_⟩
    simp only [Function.comp_apply]
    by_contra hne
    have h1 := (hO (Q i)).2 y hy
    have h2 := hi (O (Q i)) (hO (Q i)).1 hne
    exact absurd h1 (not_le.mpr h2)
