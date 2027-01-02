import AFTD.Prelude

/-!
# kneser_overlap_cut_normalize

Topic: combinatorics   Node: d52f7e31348c

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

For an involution c, compare monotone rank thresholds in [0,N] and their duals. Replacing each t(z) by the larger of t(z) and N−t(cz) preserves the sum of the two miss indicators at every rank. It also preserves difference bounds compatible with c and gives complementary sums at least N.
-/

open Finset in
theorem kneser_overlap_cut_normalize {ι : Type*} {N : ℕ}
    (c : ι → ι) (cc : ∀ z, c (c z) = z)
    (R : ι → ι → ℕ) (rev : ∀ z w, R (c w) (c z) = R z w)
    (t : ι → ℕ) (cap : ∀ z, t z ≤ N)
    (lip : ∀ z w, t w ≤ t z + R z w) :
    ∃ T : ι → ℕ, (∀ z, T z ≤ N) ∧ (∀ z, N ≤ T z + T (c z)) ∧
      (∀ z w, T w ≤ T z + R z w) ∧
      ∀ z (j : ℕ), (if j < T z then 1 else 0) + (if j+T (c z) < N then 1 else 0) =
        (if j < t z then 1 else 0) + (if j+t (c z) < N then 1 else 0) := by
  let T (z : ι) := max (t z) (N-t (c z))
  refine ⟨T,?_,?_,?_,?_⟩
  · intro z
    exact max_le (cap _) (Nat.sub_le _ _)
  · intro z
    unfold T
    omega
  · intro z w
    have a := lip z w
    have b := lip (c w) (c z)
    rw [rev] at b
    unfold T
    omega
  · intro z j
    unfold T
    rw [cc]
    split_ifs <;> omega
