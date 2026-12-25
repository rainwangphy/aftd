import AFTD.Prelude

/-!
# metric_voting_pure_nash

Topic: social_choice   Node: 8446491cff09

Provenance: formalization of a published result. Source: arXiv:2612.38211 Section 2, Definition 1

Given a metric space S, a number of voters n : ℕ, a voting mechanism M : (Fin n → S) → S, a candidate set C : Finset S, a voter location profile x : Fin n → S, and a strategy profile s : Fin n → S, metric_voting_pure_nash M C x s holds if every voter i : Fin n reports a candidate s i ∈ C, and for every voter i : Fin n and candidate c ∈ C, dist (x i) (M s) ≤ dist (x i) (M (Function.update s i c)).
-/

open scoped Classical in
/-- Pure Nash equilibrium of a single-candidate voting mechanism in a metric space. -/
def metric_voting_pure_nash {S : Type*} [MetricSpace S] {n : ℕ} (M : (Fin n → S) → S)
    (C : Finset S) (x : Fin n → S) (s : Fin n → S) : Prop := (∀ i, s i ∈ C) ∧
  ∀ (i : Fin n) (c : S), c ∈ C → dist (x i) (M s) ≤ dist (x i) (M (Function.update s i c))
