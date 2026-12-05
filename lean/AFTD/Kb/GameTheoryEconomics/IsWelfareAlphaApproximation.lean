import AFTD.Prelude

/-!
# is_welfare_alpha_approximation

Topic: mechanism_design   Node: a59f7bfbd816

Provenance: formalization of a published result. Source: arXiv:2612.01633 Section 2.1

For a finite bidder type ι and bidder-dependent signal spaces S : ι → Type*, an allocation rule alloc : ι → ((k : ι) → S k) → ℝ achieves an α-approximation to optimal social welfare for valuation profile v : ι → ((k : ι) → S k) → ℝ if for every signal profile s : (k : ι) → S k and every bidder i : ι, v i s ≤ α * ∑ j, alloc j s * v j s.
-/

/-- Social welfare alpha-approximation guarantee -/
def is_welfare_alpha_approximation {ι : Type*} [Fintype ι] {S : ι → Type*}
    (alloc : ι → ((k : ι) → S k) → ℝ) (v : ι → ((k : ι) → S k) → ℝ) (α : ℝ) : Prop := ∀ s i, v i s ≤ α * ∑ j, alloc j s * v j s
