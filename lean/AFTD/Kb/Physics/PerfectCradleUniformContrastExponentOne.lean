import AFTD.Prelude
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.Physics.ThreeMassOddGapChainContrastLeOneAddTwoDiv
import AFTD.Kb.Physics.ThreeMassOddGapChainContrastExponentAboveTwo
import AFTD.Kb.Physics.PerfectCradleUniformContrastIffGapThree
import AFTD.Kb.Physics.PerfectCradleThreeGapJoin
import AFTD.Kb.Physics.CradleBinaryParityRounding
import AFTD.Kb.Physics.SpringChainTightReference
import AFTD.Kb.Physics.SpringChainTightContrast
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# perfect_cradle_uniform_contrast_exponent_one

Topic: classical_mechanics   Node: 4d1ceaafdea4

Provenance: original. Related work: Open problem OP-3551, posed here on arXiv:2008.01685 (Phys. Rev. E 102, 023005 (2020), on mass-spring chains acting as a perfect Newton's cradle): the paper's inverse construction allows any odd gap list but gives no uniform control of the contrast of masses and springs; the equal-gap solution has growing contrast.

Conjunction of two claims. (1) There is a real C such that for all natural numbers n ≥ 1 and all odd natural numbers D ≥ 3 there are m : Fin (n + 1) → ℝ and k : Fin n → ℝ with is_odd_gap_symmetric_spring_chain n D m k and spring_chain_contrast m k ≤ 1 + C / D. (2) For every real α > 1 and every real C' > 0 there are natural numbers n ≥ 1 and D ≥ 3, D odd, such that every m : Fin (n + 1) → ℝ and k : Fin n → ℝ with is_odd_gap_symmetric_spring_chain n D m k satisfy 1 + C' / D^α < spring_chain_contrast m k (D^α a real power). Here the chain has N = n + 1 ≥ 2 masses and n springs.
-/

theorem perfect_cradle_uniform_contrast_exponent_one :
    (∃ C : ℝ, ∀ n D : ℕ, 1 ≤ n → Odd D → 3 ≤ D →
      ∃ (m : Fin (n + 1) → ℝ) (k : Fin n → ℝ), is_odd_gap_symmetric_spring_chain n D m k ∧
        spring_chain_contrast m k ≤ 1 + C / (D : ℝ)) ∧
    (∀ α : ℝ, 1 < α → ∀ C' : ℝ, 0 < C' → ∃ n D : ℕ, 1 ≤ n ∧ Odd D ∧ 3 ≤ D ∧
      ∀ (m : Fin (n + 1) → ℝ) (k : Fin n → ℝ), is_odd_gap_symmetric_spring_chain n D m k →
        1 + C' / (D : ℝ) ^ α < spring_chain_contrast m k) := by
  apply perfect_cradle_uniform_contrast_iff_gap_three.mpr
  apply perfect_cradle_three_gap_join (fun N z d => cradle_binary_parity_rounding N z d)
  intro n hn
  have pn : 10^21 ≤ n := by omega
  obtain ⟨B,s,b,d,u,pb,sb,ps,ss,tune,c,g,f,u0,mono,gap,V⟩ := spring_chain_tight_reference pn
  exact ⟨B,s,b,d,u,pb,sb,ps,ss,tune,c,g,f,u0,mono,gap,V,
    spring_chain_tight_contrast pn pb sb (by linarith : 0<s) c g f⟩
