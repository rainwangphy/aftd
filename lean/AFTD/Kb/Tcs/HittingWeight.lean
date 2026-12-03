import AFTD.Prelude
import AFTD.Kb.Tcs.MinimalHittingSets

/-!
# hitting_weight

Topic: graphs   Node: 46c836c8a4e7

Provenance: formalization of a published result. Source: arXiv:2612.00371, Section 1

For a natural number s and a finite family of finite sets F, the hitting weight hitting_weight s F is the sum over all T in minimal_hitting_sets F of (s : ℝ) ^ (- (T.card : ℤ)).
-/

open Finset in
open Classical in
/-- The total hitting weight W_s of a family of sets, summing s^(-|T|) over all inclusion-minimal hitting sets T. -/
noncomputable def hitting_weight {α : Type*} [DecidableEq α] (s : ℕ) (F : Finset (Finset α)) : ℝ :=
  ∑ T ∈ minimal_hitting_sets F, (s : ℝ) ^ (- (T.card : ℤ))
