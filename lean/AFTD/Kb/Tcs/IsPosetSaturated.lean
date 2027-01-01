import AFTD.Prelude
import AFTD.Kb.Tcs.PosetHasInducedCopy

/-!
# is_poset_saturated

Topic: combinatorics   Node: 4bce7cbd5c48

Provenance: formalization of a published result. Source: arXiv:2612.44961 Sec. 1

A family F of subsets of {0, ..., n-1} is P-saturated if F does not contain an induced copy of P, but for every subset S of {0, ..., n-1} not in F, the family F ∪ {S} contains an induced copy of P.
-/

/-- A family F of subsets of Fin n is P-saturated if F contains no induced copy of P, but adding any set not in F creates one. -/
def is_poset_saturated (P : Type*) [PartialOrder P] {n : ℕ} (F : Finset (Finset (Fin n))) : Prop := ¬ poset_has_induced_copy P F ∧ ∀ S, S ∉ F → poset_has_induced_copy P (insert S F)
