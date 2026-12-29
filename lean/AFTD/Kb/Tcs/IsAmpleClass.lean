import AFTD.Prelude

/-!
# is_ample_class

Topic: learning   Node: edc9bd99901e

Provenance: formalization of a published result. Source: arXiv:2612.41877 Section 2 line 136; Bandelt et al. 2006

A finite set C of Boolean functions X → Bool on a finite type X is ample if C is nonempty and its cardinality C.card equals the number of finite subsets S : Finset X shattered by C, where S is shattered if every function f : S → Bool is the restriction to S of some c ∈ C.
-/

open scoped Classical in
/-- A concept class C is ample if it is nonempty and its cardinality equals the number of sets it shatters. -/
noncomputable def is_ample_class {X : Type*} [Fintype X] [DecidableEq X] (C : Finset (X → Bool)) : Prop :=
  let is_shattered := fun (S : Finset X) => ∀ f : S → Bool, ∃ c ∈ C, ∀ x : S, c (x : X) = f x
  C.Nonempty ∧ C.card = (Finset.univ.filter is_shattered).card
