import AFTD.Prelude

/-!
# is_ex_post_tie

Topic: mechanism_design   Node: a911a4f71927

Provenance: formalization of a published result. Source: arXiv:2612.01633 Section 2.2

For bidders ι with bidder-dependent signal spaces S : ι → Type*, a mechanism with bidder-first allocation rule alloc : ι → ((k : ι) → S k) → ℝ and bidder-first payment rule pay : ι → ((k : ι) → S k) → ℝ is ex-post truthful in expectation for valuation profile v : ι → ((k : ι) → S k) → ℝ if for every bidder i : ι, every true signal profile s : (k : ι) → S k, and every reported signal bi : S i, v i s * alloc i (Function.update s i bi) - pay i (Function.update s i bi) ≤ v i s * alloc i s - pay i s.
-/

/-- Ex-post truthfulness in expectation for a direct mechanism -/
def is_ex_post_tie {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    (alloc pay : ι → ((k : ι) → S k) → ℝ) (v : ι → ((k : ι) → S k) → ℝ) : Prop := ∀ (i : ι) (s : (k : ι) → S k) (bi : S i),
    v i s * alloc i (Function.update s i bi) - pay i (Function.update s i bi) ≤
      v i s * alloc i s - pay i s
