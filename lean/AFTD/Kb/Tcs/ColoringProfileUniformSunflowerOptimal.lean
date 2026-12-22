import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.GraphIndepPoly
import AFTD.Kb.Tcs.IsSunflower
import AFTD.Kb.Tcs.ColoringProfileUniformSunflowerOptimalEdge
import AFTD.Kb.Tcs.ColoringProfileFactorTwelveLow
import AFTD.Kb.Tcs.ColoringProfileFactorTwelveHigh
import AFTD.Kb.Tcs.ColoringProfileFactorMiddle
import AFTD.Kb.Tcs.ColoringProfileThreeBudget
import AFTD.Kb.Tcs.ColoringProfileFactorReduction
import AFTD.Kb.Tcs.ColoringProfileUniformSunflowerOptimalOfBudget
import AFTD.Kb.Tcs.ColoringProfileUniformSunflowerOptimal256
import AFTD.Kb.Tcs.ColoringProfileFactorExceptional
import AFTD.Kb.Tcs.ColoringProfileFactorShifted
import AFTD.Kb.Tcs.ColoringProfilePlaneBundle
import AFTD.Kb.Tcs.ColoringProfileFactorDual

/-!
# coloring_profile_uniform_sunflower_optimal

Topic: information   Node: b48650014af5

Provenance: formalization of a published result. Source: Bariffi, Cohen, Wachter-Zeh and Yaakobi, Capacity and Reconstructibility of Coloring Channels, arXiv:2612.27023, Conjecture VII.14 via Definition II.12, Theorem IV.13 and Theorem VI.7(1a).

Given natural numbers t and c at least 2, there is a real ρ>0 with (c:ℝ)ρ<1 such that xρ ≤ (1−(c−x)ρ)^t for all natural x<c, with equality for some natural x<c. Moreover, for this same ρ, for every natural q and every F : Finset (Finset (Fin q)) of cardinality t whose members all have cardinality c and whose union F.biUnion id is Finset.univ, let P = graph_indep_poly (coloring_profile_covered_graph F), using classical decidability of adjacency. Then P evaluated at −z is positive for every real z with 0≤z<ρ, and P evaluated at −ρ is zero if and only if there is a K : Finset (Fin q) with IsSunflower F K, K.card < c and K.card times ρ equal to (1−(c−K.card)ρ)^t. All cardinalities are cast to the reals before subtraction in these polynomial expressions.
-/

set_option maxHeartbeats 3000000

theorem coloring_profile_uniform_sunflower_optimal
    (t c : ℕ) (ht : 2 ≤ t) (hc : 2 ≤ c) :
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
  rcases hc.eq_or_lt with h|h
  · exact coloring_profile_uniform_sunflower_optimal_edge t c ht hc h.symm
  rcases lt_or_ge t 256 with ht'|ht'
  · apply coloring_profile_uniform_sunflower_optimal_of_budget t c ht hc
    intro q F z hs hf _ hz hcz hcore hproper
    rcases lt_or_ge t 4 with ht4|ht4
    · obtain ⟨x,hx,hx'⟩ := hproper
      exact coloring_profile_three_budget (by omega) hs hf hz hcz hcore (by omega) ⟨x,hx,hx'⟩
    refine coloring_profile_factor_reduction ht4 ht' hc hs hf hz hcz hcore ?_ hproper
    intro Z hZ hcZ hc1 he M hm hm'
    by_cases hM : M ≤ 4/3 ∨ (5 ≤ t ∧ M ≤ 1387/1000)
    · exact coloring_profile_factor_middle ht4 ht' hc hZ hcZ hc1 he (by linarith) hM
    push Not at hM
    by_cases ha : ColoringWindow.allowed t c
    · rcases lt_or_ge t 23 with h23|h23
      · exact coloring_profile_factor_twelve_low ht4 h23 ha hZ hcZ hc1 hM.1 hm'
      exact coloring_profile_factor_twelve_high h23 ht' ha hZ hcZ hc1 (hM.2 (by omega)) hm'
    have hc3 : 3 ≤ c := by omega
    have hc12 : c < 12 := lt_of_not_ge fun h => ha (ColoringWindow.large _ h)
    have hres : ColoringWindow.residual t c = true := by
      cases e : ColoringWindow.residual t c
      · exact (ha ⟨hc3,Or.inr e⟩).elim
      exact rfl
    rcases lt_or_ge t 12 with h12|h12
    · exact coloring_profile_factor_exceptional ht4 h12 hc3 hc12 hres hZ hcZ hc1 he hM.1 hM.2 hm'
    exact coloring_profile_factor_shifted hc3 hc12 h12 ht' hres hZ hcZ hc1 he (hM.2 (by omega)) hm'
  exact coloring_profile_uniform_sunflower_optimal_256 t c ht' hc
