import AFTD.Prelude
import AFTD.Kb.Tcs.IsCompletion

/-!
# covering_number

Topic: graphs   Node: 3b522cb80477

Provenance: formalization of a published result. Source: arXiv:2612.00371 Section 2

For a type α with decidable equality, a natural number ℓ, and a finite family ℱ of finite subsets of α, covering_number ℓ ℱ is the infimum sInf of {n : ℕ | ∃ 𝒞 : Finset (Finset α), is_completion ℓ ℱ 𝒞 ∧ 𝒞.card = n}.
-/

/-- The covering number cov_ℓ(ℱ) is the minimum cardinality of a completion of ℱ. -/
noncomputable def covering_number {α : Type*} [DecidableEq α] (ℓ : ℕ) (ℱ : Finset (Finset α)) : ℕ :=
  sInf {n : ℕ | ∃ 𝒞 : Finset (Finset α), is_completion ℓ ℱ 𝒞 ∧ 𝒞.card = n}
