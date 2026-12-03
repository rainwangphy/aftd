import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# pinwheel_four_team_fold_property

Topic: algorithms   Node: 9cb40e2cf2e3

Provenance: helper lemma. Candidate bottleneck for OP-2742; experiments 48319 and 48324.

The proposition that every four-team instance with strictly increasing periods, positive multiplicities below their periods, and density at least 139/120 admits a covering schedule after folding at least one whole team and rounding the three remaining periods upward.
-/

def pinwheel_four_team_fold_property : Prop :=∀ (a x : Fin 4 → ℕ), StrictMono a →
    (∀ i, 2 ≤ a i) → (∀ i, 0 < x i ∧ x i < a i) →
    (139 : ℝ)/120 ≤ ∑ i, (x i : ℝ)/(a i : ℝ) →
    ∃ (i : Fin 4) (f : ℕ → (Σ j : {j : Fin 4 // j ≠ i}, Fin (x j.val))),
      ∀ t u, t < u → f t = f u →
        (a (f t).1.val * (a i - x i) + a i - 1) / a i ≤ u-t
