import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileFactorWide
import AFTD.Kb.Tcs.ColoringProfileFactorReduction
import AFTD.Kb.Tcs.ColoringProfileUniformSunflowerOptimalOfBudget
import AFTD.Kb.Tcs.ColoringProfileUniformSunflowerOptimal256
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.GraphIndepPoly
import AFTD.Kb.Tcs.IsSunflower

/-!
# coloring_profile_uniform_sunflower_optimal_wide

Topic: information   Node: f347b8a99050

Provenance: original. Related work: arXiv:2612.27023, Conjecture VII.14 for t ≥ 23, c ≥ 1000. Compare Theorems VII.9–13 and the previous exact bound coloring_profile_uniform_sunflower_optimal_256.

For all natural t ≥ 23 and c ≥ 1000 there exists a real ρ > 0 with cρ < 1 such that every natural x < c satisfies xρ ≤ (1 − (c−x)ρ)^t and at least one gives equality. For that same ρ, for every natural q and family F of t distinct c-element subsets covering Fin q, the independence polynomial P of the graph joining distinct symbols in a common row satisfies P(−z)>0 for every real 0 ≤ z < ρ. Also P(−ρ)=0 if and only if F is a sunflower with a common core of size x < c satisfying xρ = (1 − (c−x)ρ)^t. All numerical factors in the inequalities are real.
-/

theorem coloring_profile_uniform_sunflower_optimal_wide
    (t c : ℕ) (ht : 23 ≤ t) (hc : 1000 ≤ c) :
    ∃ ρ : ℝ, 0 < ρ ∧ (c : ℝ) * ρ < 1 ∧
      (∀ x : ℕ, x < c → (x : ℝ) * ρ ≤ (1 - ((c : ℝ) - x) * ρ) ^ t) ∧
      (∃ x : ℕ, x < c ∧ (x : ℝ) * ρ = (1 - ((c : ℝ) - x) * ρ) ^ t) ∧
      ∀ (q : ℕ) (F : Finset (Finset (Fin q))), F.card = t →
        (∀ I ∈ F, I.card = c) → F.biUnion id = Finset.univ →
        let G := coloring_profile_covered_graph F
        letI : DecidableRel G.Adj := Classical.decRel _
        let P := graph_indep_poly G
        (∀ z : ℝ, 0 ≤ z → z < ρ → 0 < P.eval (-z)) ∧
        (P.eval (-ρ) = 0 ↔ ∃ K : Finset (Fin q), IsSunflower F K ∧ K.card < c ∧
          (K.card : ℝ) * ρ = (1 - ((c : ℝ) - K.card) * ρ) ^ t) := by
  have hc2 : 2 ≤ c := by omega
  rcases lt_or_ge t 256 with ht'|ht'
  · apply coloring_profile_uniform_sunflower_optimal_of_budget t c (by omega) hc2
    intro q F z hs hf _ hz hcz hcore hproper
    refine coloring_profile_factor_reduction (by omega) ht' hc2 hs hf hz hcz hcore ?_ hproper
    intro Z hZ hcZ hc1 _ M hm hm'
    exact coloring_profile_factor_wide ht ht' hc hZ hcZ hc1 hm.le hm'
  exact coloring_profile_uniform_sunflower_optimal_256 t c ht' hc2
