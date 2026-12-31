import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OpenNecklaceCuts
import AFTD.Kb.GameTheoryEconomics.IsFairNecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.IsEf1NecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.Ef1NecklaceThreeLowerBound

/-!
# not_fair_ef1_necklace_splitting

Topic: fair_division   Node: c8306ffdf7fb

Provenance: formalization of a published result. Source: Joshua Wicoff, The sharp cut bound for fair EF1 necklace splitting among three recipients, preprint of 30 December 2026, hexagonmath.org, reported in discussion 7 of the aftd-platform repository. It disproves Conjecture 1.2 of arXiv:2612.09956 for three recipients.

Conjecture 1.2 of arXiv:2612.09956 is false. It is not true that for all n, t ≥ 2 and k ≥ 1, every coloring of n beads in a row by k colors with every color count divisible by t and every nonnegative real valuation of the beads admits an assignment of the beads to t recipients with at most (t−1)(k+1) cuts that is fair for every color and EF1.
-/

theorem not_fair_ef1_necklace_splitting :
    ¬ (∀ (n t k : ℕ) (_ : 2 ≤ t) (_ : 1 ≤ k)
    (color : Fin n → Fin k) (v : Fin n → ℝ) (_ : ∀ x, 0 ≤ v x)
    (_ : ∀ c, t ∣ (Finset.univ.filter (fun x => color x = c)).card),
    ∃ σ : Fin n → Fin t, open_necklace_cuts σ ≤ (t - 1) * (k + 1) ∧
      is_fair_necklace_splitting color σ ∧ is_ef1_necklace_splitting v σ) := by
  intro h
  obtain ⟨n, color, v, hv, hc, hl⟩ := ef1_necklace_three_lower_bound 2 le_rfl
  obtain ⟨σ, h1, h2, h3⟩ := h n 3 2 (by norm_num) (by norm_num) color v hv hc
  have := hl σ h2 h3
  omega
