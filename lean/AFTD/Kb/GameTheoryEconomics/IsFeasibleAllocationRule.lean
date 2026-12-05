import AFTD.Prelude

/-!
# is_feasible_allocation_rule

Topic: mechanism_design   Node: 50056dd7ae34

Provenance: formalization of a published result. Source: arXiv:2612.01633 Section 2.1

For a finite bidder type ι and bidder-dependent signal spaces S : ι → Type*, an allocation rule alloc : ι → ((k : ι) → S k) → ℝ is feasible if 0 ≤ alloc i s for all bidders i and profiles s, and ∑ i, alloc i s ≤ 1 for all profiles s.
-/

/-- Feasibility of a single-item allocation rule -/
def is_feasible_allocation_rule {ι : Type*} [Fintype ι] {S : ι → Type*}
    (alloc : ι → ((k : ι) → S k) → ℝ) : Prop := (∀ i s, 0 ≤ alloc i s) ∧ (∀ s, (∑ i, alloc i s) ≤ 1)
