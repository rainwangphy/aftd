import AFTD.Prelude
import AFTD.Kb.Tcs.GuessProtocol
import AFTD.Kb.Tcs.GuessProtocolCost
import AFTD.Kb.Tcs.GuessProtocolRun

/-!
# has_randomized_pp_cost_le

Topic: communication   Node: f5f5bdc24e5e

Provenance: formalization of a published result. Source: scout/2612-35214-inner-product-is-hard-for-randomized-pp-protocols.md:330

A Boolean function f : X → Y → Bool has randomized PP communication cost at most C with error at most ε if there exists a finite nonempty index type ι, a probability distribution prob on ι with non-negative weights summing to 1, and a family of guess protocols proto : ι → GuessProtocol X Y each having cost at most C, such that for all x : X and y : Y, the sum of prob i over indices where guess_protocol_run (proto i) x y ≠ f x y is at most ε.
-/

/-- A function has randomized PP communication complexity at most C with error ε if there exists a distribution over guess protocols of cost at most C with error at most ε on every input. -/
def has_randomized_pp_cost_le {X Y : Type*} (f : X → Y → Bool) (ε : ℝ) (C : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι)
    (prob : ι → ℝ) (_ : ∀ i, 0 ≤ prob i) (_ : ∑ i, prob i = 1)
    (proto : ι → GuessProtocol X Y),
    (∀ i, guess_protocol_cost (proto i) ≤ C) ∧
    (∀ x y, (∑ i ∈ Finset.univ.filter (fun i => guess_protocol_run (proto i) x y ≠ f x y), prob i) ≤ ε)
