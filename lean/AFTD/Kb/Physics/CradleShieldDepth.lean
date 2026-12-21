import AFTD.Prelude

/-!
# cradle_shield_depth

Topic: classical_mechanics   Node: 6bef052251e7

Provenance: formalization of a published result. Source: knowledgebase OP-4078; arXiv:2008.01685

The boundary shielding depth h for a chain of length n with protection parameter θ ∈ [0, 1), defined as 0 if θ = 0 and ⌊n^θ⌋ otherwise.
-/

/-- Shielding depth h for a chain of length n with protection parameter θ ∈ [0, 1). -/
noncomputable def cradle_shield_depth (θ : ℝ) (n : ℕ) : ℕ := if θ = 0 then 0 else Nat.floor ((n : ℝ) ^ θ)
