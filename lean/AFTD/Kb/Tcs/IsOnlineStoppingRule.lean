import AFTD.Prelude

/-!
# IsOnlineStoppingRule

Topic: online_algorithms   Node: 3e1698c5ac7b

Provenance: formalization of a published result. Source: arXiv:2612.01408 Section 2

Given types alpha and natural number n, a stopping rule tau : (Fin n -> alpha) -> Option (Fin n) satisfies IsOnlineStoppingRule if for all v, v' : Fin n -> alpha and every i : Fin n, whenever v j = v' j for all j <= i, tau v = some i if and only if tau v' = some i.
-/

/-- An online stopping rule on horizon n: stopping at step i depends only on values observed up to step i. -/
def IsOnlineStoppingRule {α : Type*} {n : ℕ} (τ : (Fin n → α) → Option (Fin n)) : Prop :=
  ∀ (v v' : Fin n → α) (i : Fin n), (∀ j ≤ i, v j = v' j) → (τ v = some i ↔ τ v' = some i)
