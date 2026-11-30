import AFTD.Prelude

/-!
# is_offline_opt_hitting_size

Topic: online_algorithms   Node: 35bcdcd4043d

Provenance: formalization of a published result. Source: arXiv:2611.31034, Definition 4

Given an ambient type α, a finite ground set P : Finset α, a list of requests reqs : List Req of an abstract request type Req, a relation hits : α → Req → Prop, and a natural number k : ℕ, is_offline_opt_hitting_size P reqs hits k asserts that there exists a sub-finset O ⊆ P of cardinality k such that every request R in reqs has some p ∈ O with hits p R, and every sub-finset O ⊆ P that hits all requests in reqs has cardinality at least k.
-/

/-- Predicate asserting that k is the minimum hitting set size for a request sequence. -/
def is_offline_opt_hitting_size {α Req : Type*} (P : Finset α) (reqs : List Req)
    (hits : α → Req → Prop) (k : ℕ) : Prop := (∃ O ⊆ P, (∀ R ∈ reqs, ∃ p ∈ O, hits p R) ∧ O.card = k) ∧
   (∀ O ⊆ P, (∀ R ∈ reqs, ∃ p ∈ O, hits p R) → k ≤ O.card)
