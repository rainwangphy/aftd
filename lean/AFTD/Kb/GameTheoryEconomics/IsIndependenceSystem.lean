import AFTD.Prelude

/-!
# is_independence_system

Topic: mechanism_design   Node: e419f41f8b40

Provenance: formalization of a published result. Source: arXiv:2612.01278, Section 2 (independence system: a nonempty downward-closed family of subsets of the ground set). Here the family is a predicate on finite subsets of a type U; nonemptiness is stated as independence of the empty set, equivalent under downward closure.

Definition. With U : Type* implicit, is_independence_system takes Indep : Finset U → Prop and returns the Prop: Indep ∅ ∧ ∀ S T : Finset U, Indep S → T ⊆ S → Indep T. That is, the empty set is independent and every subset of an independent set is independent.
-/

def is_independence_system {U : Type*} (Indep : Finset U → Prop) : Prop := Indep ∅ ∧ ∀ S T : Finset U, Indep S → T ⊆ S → Indep T
