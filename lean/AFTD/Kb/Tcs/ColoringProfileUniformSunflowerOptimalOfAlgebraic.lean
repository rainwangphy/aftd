import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileUniformSunflowerOptimalOfBudget
import AFTD.Kb.Tcs.ColoringProfileBudgetOfIntegerDual
import AFTD.Kb.Tcs.ColoringProfileDualRadial
import AFTD.Kb.Tcs.ColoringProfileDualOfAlgebraic
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.IsSunflower
import AFTD.Kb.Tcs.GraphIndepPoly
import AFTD.Kb.Tcs.ColoringProfileIntegerResidual

/-!
# coloring_profile_uniform_sunflower_optimal_of_algebraic

Topic: information   Node: 9148659918a1

Provenance: original. Related work: Conditional form of arXiv:2612.27023, Conjecture VII.14. Experiments 71346, 71347, 71385, 71388, 71393, 71396, 71398 and 71399 guided the pair constraints. The certificate search is implemented in coloring_algebraic_certificate.

Let t,c be natural numbers at least two. Suppose R>0, cR<1 and some natural x<c satisfies (1−(c−x)R)^t ≤ xR. Suppose coloring_profile_algebraic_test t c R holds. This requires scalar witnesses for core, residual letter and incidence counts. Each witness consists of a strip refinement N, denominator bound D and four dual coefficients. For each feasible support size and pair load strip it bounds the minimum of the rational discounted cost, the reciprocal integer row product bound and 1/D by the dual expression on a single interval of harmonic row loads. Then there is a real ρ>0 with (c:ℝ)ρ<1 such that xρ ≤ (1−(c−x)ρ)^t for all natural x<c, with equality for some natural x<c. Moreover, for this same ρ, for every natural q and every F : Finset (Finset (Fin q)) of cardinality t whose members all have cardinality c and whose union F.biUnion id is Finset.univ, let P = graph_indep_poly (coloring_profile_covered_graph F), using classical decidability of adjacency. Then P evaluated at −z is positive for every real z with 0≤z<ρ, and P evaluated at −ρ is zero if and only if there is a K : Finset (Fin q) with IsSunflower F K, K.card < c and K.card times ρ equal to (1−(c−K.card)ρ)^t. All cardinalities are cast to the reals before subtraction in these polynomial expressions.
-/

theorem coloring_profile_uniform_sunflower_optimal_of_algebraic
    (t c : ℕ) (ht : 2 ≤ t) (hc : 2 ≤ c) (R : ℝ) (hR : 0 < R) (hcR : c*R < 1)
    (hcross : ∃ x : ℕ, x < c ∧ (1 - ((c : ℝ)-x)*R)^t ≤ (x : ℝ)*R)
    (halg : coloring_profile_algebraic_test t c R) :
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
  have htest := coloring_profile_dual_of_algebraic hR hcR halg
  apply coloring_profile_uniform_sunflower_optimal_of_budget t c ht hc
  intro q F z hs hcard _ hz hcz hcore hp
  have hzR : z ≤ R := by
    by_contra! hlt
    obtain ⟨x,hx,hxR⟩ := hcross
    have hx' : (x : ℝ) < c := by exact_mod_cast hx
    have hpos : 0 ≤ 1-((c : ℝ)-x)*z := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) x) hz.le]
    exact (lt_irrefl _ ((hcore x hx).trans_lt
      ((pow_lt_pow_left₀
        (sub_lt_sub_left (mul_lt_mul_of_pos_left hlt (sub_pos.mpr hx')) _) hpos (by omega)).trans_le
        (hxR.trans (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _))))))
  exact coloring_profile_budget_of_integer_dual hs hcard hz hcz
    (coloring_profile_dual_radial hz hzR hcR htest) hp
