import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedTripleTwoCutoffs
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneOfSingleBadCore
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# balanced_ef_one_one_two_cutoffs

Topic: fair_division   Node: 99d96216f6c9

Provenance: helper lemma. IN-3369, OP-3985. Balanced Fair Division, arXiv:2612.29275 §7. Allocation consequence of balanced_triple_two_cutoffs.

For n ≥ 2 observers on 4n items with arbitrary set scores, suppose each observer has two cutoffs t ≤ h. Each pair has at most two completions to a triple below t, and the minimum triple score in each quartet whose triples all exceed t is h. There is a complete allocation with four items each in which for each ordered pair of observers the first weakly prefers its own remainder after deleting at most one item from each of the two bundles.
-/

theorem balanced_ef_one_one_two_cutoffs (n : ℕ) (hn : 2 ≤ n)
    (v : Fin n → Finset (Fin (4*n)) → ℝ)
    (t h : Fin n → ℝ) (le : ∀ i, t i ≤ h i)
    (low : ∀ i, ∀ p : Finset (Fin (4*n)), p.card = 2 → ∀ L : Finset (Fin (4*n)),
      Disjoint p L → (∀ x ∈ L, v i (insert x p) < t i) → L.card ≤ 2)
    (top : ∀ i, ∀ Q : Finset (Fin (4*n)), Q.card = 4 →
      (∀ Y ⊆ Q, Y.card = 3 → t i < v i Y) →
      (∀ Y ⊆ Q, Y.card = 3 → h i ≤ v i Y) ∧ (∃ Y ⊆ Q, Y.card = 3 ∧ v i Y ≤ h i)) :
    ∃ σ : Fin (4*n) → Fin n,
      (∀ i, (bundle_of σ i).card = 4) ∧
      ∀ i j : Fin n, ∃ X ⊆ bundle_of σ i, ∃ Y ⊆ bundle_of σ j,
        X.card ≤ 1 ∧ Y.card ≤ 1 ∧
        v i (bundle_of σ j \ Y) ≤ v i (bundle_of σ i \ X) := by
  obtain ⟨C, card, sep, one, few⟩ := balanced_triple_two_cutoffs n hn v t h le low top
  have hn' : 0 < n := by omega
  exact balanced_ef_one_one_of_single_bad_core n 3 hn' v C (fun i => (card i).1) sep one few
