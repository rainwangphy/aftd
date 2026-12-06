import AFTD.Prelude

/-!
# onlineStoppingValue

Topic: online_algorithms   Node: 388d2d2ca58d

Provenance: formalization of a published result. Source: arXiv:2612.01408 Section 2

The realized reward obtained by a stopping rule tau on a sequence v of length n: v i if tau v = some i, and 0 if tau v = none.
-/

/-- The payoff obtained by stopping rule tau on value sequence v. -/
def onlineStoppingValue {n : ℕ} (τ : (Fin n → ℝ) → Option (Fin n)) (v : Fin n → ℝ) : ℝ :=
  match τ v with
  | some i => v i
  | none => 0
