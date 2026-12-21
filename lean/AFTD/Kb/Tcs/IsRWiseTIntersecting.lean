import AFTD.Prelude

/-!
# is_r_wise_t_intersecting

Topic: combinatorics   Node: dd6415e1a212

Provenance: formalization of a published result. Source: arXiv:2612.29659, Section 1

Given natural numbers r and t, a collection F : Finset (Finset α) of subsets of a finite type α with decidable equality is r-wise t-intersecting if for every function f : Fin r → Finset α whose values all lie in F (repetitions allowed), the intersection of the sets f k has cardinality at least t, that is, t ≤ (Finset.univ.filter (fun x => ∀ k, x ∈ f k)).card.
-/

/-- A family F : Finset (Finset α) is r-wise t-intersecting if any r members have intersection of size at least t. -/
def is_r_wise_t_intersecting {α : Type*} [Fintype α] [DecidableEq α] (r t : ℕ)
    (F : Finset (Finset α)) : Prop := ∀ f : Fin r → Finset α, (∀ k, f k ∈ F) →
    t ≤ (Finset.univ.filter (fun x => ∀ k, x ∈ f k)).card
