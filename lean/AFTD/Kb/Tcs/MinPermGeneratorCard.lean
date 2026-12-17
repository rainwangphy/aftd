import AFTD.Prelude
import AFTD.Kb.Tcs.PermAgreementClosure

/-!
# min_perm_generator_card

Topic: combinatorics   Node: fc2758c5d96f

Provenance: formalization of a published result. Source: arXiv:1408.2559

For a finite set F of permutations of Fin n (F : Finset (Equiv.Perm (Fin n))), min_perm_generator_card F is the infimum in ℕ of all cardinalities A.card of sub-finsets A ⊆ F such that perm_agreement_closure A = F.
-/

/-- The minimum cardinality g(F) of a generating sub-finset A ⊆ F with I(A) = F. -/
noncomputable def min_perm_generator_card {n : ℕ} (F : Finset (Equiv.Perm (Fin n))) : ℕ := sInf {k : ℕ | ∃ A ⊆ F, perm_agreement_closure A = F ∧ A.card = k}
