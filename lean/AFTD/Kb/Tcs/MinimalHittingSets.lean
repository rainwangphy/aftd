import AFTD.Prelude

/-!
# minimal_hitting_sets

Topic: graphs   Node: 18e4dcee6aec

Provenance: formalization of a published result. Source: arXiv:2612.00371, Section 1

For a finite family of finite sets F, minimal_hitting_sets F is the finset of all T in the powerset of the union of F such that T intersects every member of F and no proper subset of T in T.ssubsets intersects every member of F.
-/

open Finset in
open Classical in
/-- The finset of inclusion-minimal hitting sets of a finite set family. -/
noncomputable def minimal_hitting_sets {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Finset (Finset α) :=
  ((F.biUnion id).powerset).filter (fun T => (∀ A ∈ F, (T ∩ A).Nonempty) ∧ ∀ S ∈ T.ssubsets, ¬ ∀ A ∈ F, (S ∩ A).Nonempty)
