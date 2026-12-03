import AFTD.Prelude
import AFTD.Kb.Tcs.MinimalHittingSets

/-!
# hitting_set_count

Topic: graphs   Node: 699041e07329

Provenance: formalization of a published result. Source: arXiv:2612.00371 Section 2

For a type α with decidable equality, a finite family ℱ of finite subsets of α, and a natural number j, hitting_set_count ℱ j is the cardinality of (minimal_hitting_sets ℱ).filter (fun T => T.card = j).
-/

/-- The number h_j(ℱ) of minimal hitting sets of ℱ having cardinality j. -/
noncomputable def hitting_set_count {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) (j : ℕ) : ℕ :=
  ((minimal_hitting_sets ℱ).filter (fun T => T.card = j)).card
