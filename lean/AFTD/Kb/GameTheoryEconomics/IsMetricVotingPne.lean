import AFTD.Prelude

/-!
# is_metric_voting_pne

Topic: social_choice   Node: 26de72b658cf

Provenance: formalization of a published result. Source: arXiv:2612.38211 Definition 1

For natural numbers n and m, a metric space S, candidate locations y : Fin m → S, voter locations x : Fin n → S, a deterministic voting mechanism M : (Fin n → Fin m) → Fin m, and a strategy profile s : Fin n → Fin m, is_metric_voting_pne M y x s asserts that for every voter i : Fin n and every alternative report c : Fin m, the distance dist (y (M s)) (x i) is at most dist (y (M (Function.update s i c))) (x i).
-/

/-- Pure Nash equilibrium of a metric voting mechanism with n voters and m candidates. -/
def is_metric_voting_pne {S : Type*} [MetricSpace S] {n m : ℕ}
    (M : (Fin n → Fin m) → Fin m)
    (y : Fin m → S) (x : Fin n → S)
    (s : Fin n → Fin m) : Prop :=
  ∀ (i : Fin n) (c : Fin m),
    dist (y (M s)) (x i) ≤ dist (y (M (Function.update s i c))) (x i)
