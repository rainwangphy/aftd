import AFTD.Prelude
import AFTD.Kb.Tcs.IsProbDensity
import AFTD.Kb.Tcs.ExpProbDensity
import AFTD.Kb.Tcs.FintypeUniformExpectation

/-!
# exp_prob_density_is_prob_density

Topic: combinatorics   Node: e6c39e1ad760

Provenance: helper lemma. arXiv:2612.03344 Lemma 8

For every function $h: G \to \mathbb{R}$ on a finite non-empty set $G$, the associated exponential density $\pi(x) = e^{h(x)} / \mathbb{E}[e^h]$ is a probability density.
-/

/-- The exponential density exp_prob_density h is a valid probability density. -/
theorem exp_prob_density_is_prob_density {G : Type*} [Fintype G] [Nonempty G] (h : G → ℝ) :
    is_prob_density (exp_prob_density (G := G) h) := by
  have h_sum_pos : 0 < ∑ x : G, Real.exp (h x) := by
    obtain ⟨x0⟩ : Nonempty G := inferInstance
    refine Finset.sum_pos' ?_ ⟨x0, Finset.mem_univ x0, Real.exp_pos _⟩
    intro x _
    exact Real.exp_nonneg _
  have hc : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hE_pos : 0 < fintype_uniform_expectation (fun y => Real.exp (h y)) := by
    dsimp [fintype_uniform_expectation]
    exact div_pos h_sum_pos hc
  have hE_ne : fintype_uniform_expectation (fun y => Real.exp (h y)) ≠ 0 := ne_of_gt hE_pos
  constructor
  · intro x
    dsimp [exp_prob_density]
    exact div_nonneg (Real.exp_nonneg _) (le_of_lt hE_pos)
  · dsimp [exp_prob_density, fintype_uniform_expectation]
    rw [← Finset.sum_div]
    rw [div_right_comm]
    exact div_self hE_ne
