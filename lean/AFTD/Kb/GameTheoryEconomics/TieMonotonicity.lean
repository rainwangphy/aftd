import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsExPostTie

/-!
# tie_monotonicity

Topic: mechanism_design   Node: 74b36acb3bd8

Provenance: helper lemma. arXiv:2612.01633 Equation 4

For bidders ι with bidder-dependent signal spaces S : ι → Type*, if alloc and pay form an ex-post truthful-in-expectation mechanism for valuation profile v, then for every bidder i : ι, signal profile s : (k : ι) → S k, and reported signal bi : S i, the product (v i (Function.update s i bi) - v i s) * (alloc i (Function.update s i bi) - alloc i s) is nonnegative.
-/

/-- Monotonicity inequality for truthful-in-expectation mechanisms -/
theorem tie_monotonicity {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    {alloc pay : ι → ((k : ι) → S k) → ℝ} {v : ι → ((k : ι) → S k) → ℝ}
    (h_tie : is_ex_post_tie alloc pay v)
    (i : ι) (s : (k : ι) → S k) (bi : S i) :
    0 ≤ (v i (Function.update s i bi) - v i s) *
        (alloc i (Function.update s i bi) - alloc i s) := by
  have h1 := h_tie i s bi
  have h2 := h_tie i (Function.update s i bi) (s i)
  simp only [Function.update_idem, Function.update_eq_self] at h2
  nlinarith
