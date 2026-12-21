import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileUniformSunflowerOptimal256
import AFTD.Kb.Tcs.ColoringProfileUniformSunflowerOptimalOfAlgebraic
import AFTD.Kb.Tcs.ColoringProfileDualOfContinuous
import AFTD.Kb.Tcs.ColoringProfileDualOfAlgebraic
import AFTD.Kb.Tcs.ColoringProfileUniformSunflowerOptimalOfBudget
import AFTD.Kb.Tcs.ColoringProfileBudgetOfIntegerDual
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.IsSunflower
import AFTD.Kb.Tcs.GraphIndepPoly

/-!
# coloring_profile_uniform_sunflower_optimal_of_continuous

Topic: information   Node: 926b8bfedca0

Provenance: original. Related work: Conditional finite reduction of arXiv:2612.27023, Conjecture VII.14 for t≥4. The continuous test is motivated by experiments 71445 and 71447. Existence of all certificates remains open.

Let t≥4 and c≥2 be natural numbers. If t<256 assume coloring_profile_finite_certificate t. This asks for positive integers Q,C and p>0 with tp^(t−1)≥1, one continuous test at tolerance t/(pC²), and an algebraic endpoint certificate for each integer row size from 2 to C−1. Then there is a real ρ>0 with (c:ℝ)ρ<1 such that xρ ≤ (1−(c−x)ρ)^t for all natural x<c, with equality for some natural x<c. Moreover, for this same ρ, for every natural q and every F : Finset (Finset (Fin q)) of cardinality t whose members all have cardinality c and whose union F.biUnion id is Finset.univ, let P = graph_indep_poly (coloring_profile_covered_graph F), using classical decidability of adjacency. Then P evaluated at −z is positive for every real z with 0≤z<ρ, and P evaluated at −ρ is zero if and only if there is a K : Finset (Fin q) with IsSunflower F K, K.card < c and K.card times ρ equal to (1−(c−K.card)ρ)^t. All cardinalities are cast to the reals before subtraction in these polynomial expressions.
-/

def coloring_profile_finite_certificate (t : ℕ) : Prop :=
  ∃ (Q C : ℕ) (p : ℝ), 1 ≤ Q ∧ 1 ≤ C ∧ 0 < p ∧ 1 ≤ t*p^(t-1) ∧
    coloring_profile_continuous_test t Q p ((t : ℝ)/p*(1/(C : ℝ))^2) ∧
    ∀ c : ℕ, 2 ≤ c → c < C → ∃ R : ℝ, 0 < R ∧ c*R < 1 ∧
      (∃ x : ℕ, x < c ∧ (1 - ((c : ℝ)-x)*R)^t ≤ (x : ℝ)*R) ∧
      coloring_profile_algebraic_test t c R

theorem coloring_profile_uniform_sunflower_optimal_of_continuous
    (t c : ℕ) (ht : 4 ≤ t) (hc : 2 ≤ c)
    (hcert : t < 256 → coloring_profile_finite_certificate t) :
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
  rcases lt_or_ge t 256 with ht'|ht'
  · obtain ⟨Q,C,p,_,hc0,hp,hopt,htest,hfinite⟩ := hcert ht'
    rcases lt_or_ge c C with hh|hh
    · obtain ⟨R,hR,hcR,hcross,htest'⟩ := hfinite c hc hh
      exact coloring_profile_uniform_sunflower_optimal_of_algebraic t c (by omega) hc R hR hcR
        hcross htest'
    apply coloring_profile_uniform_sunflower_optimal_of_budget t c (by omega) hc
    intro q F z hs hcard _ hz hcz hcore hproper
    have hC : (0 : ℝ) < C := by exact_mod_cast (show 0 < C from hc0)
    have hle : z ≤ 1/(C : ℝ) := by
      rw [le_div_iff₀ hC,mul_comm]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hh : (C : ℝ) ≤ c) hz.le).trans hcz.le
    have hε := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hle 2)
      (show 0 ≤ (t : ℝ)/p by positivity)
    exact coloring_profile_budget_of_integer_dual hs hcard hz hcz
      (coloring_profile_dual_of_continuous ht hz hcz hp hopt hε hcore htest) hproper
  exact coloring_profile_uniform_sunflower_optimal_256 t c ht' hc
