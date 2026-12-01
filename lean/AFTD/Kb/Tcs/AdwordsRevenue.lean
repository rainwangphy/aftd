import AFTD.Prelude
import AFTD.Kb.Tcs.OAWInstance

/-!
# adwords_revenue

Topic: online_algorithms   Node: fe919caf743b

Provenance: formalization of a published result. Source: arXiv:2611.35945 Section 1.1

The revenue of an allocation M on an AdWords instance I is the sum over all queries j of the bid collected from the assigned advertiser, or 0 if rejected.
-/

/-- The total revenue collected by an allocation on an AdWords instance. -/
noncomputable def adwords_revenue {n m : ℕ} (I : OAWInstance n m) (M : Fin m → Option (Fin n)) : ℝ := ∑ j, match M j with
  | some i => I.b i j
  | none => 0
