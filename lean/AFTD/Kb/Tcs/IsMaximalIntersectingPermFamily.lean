import AFTD.Prelude
import AFTD.Kb.Tcs.PermAgreementClosure

/-!
# is_maximal_intersecting_perm_family

Topic: combinatorics   Node: f6e926c88880

Provenance: formalization of a published result. Source: arXiv:1408.2559

For a finite set F of permutations of Fin n (F : Finset (Equiv.Perm (Fin n))), is_maximal_intersecting_perm_family F is the proposition that perm_agreement_closure F = F.
-/

/-- A finite family F of permutations in S_n is inclusion-maximal pairwise intersecting if F equals its agreement closure I(F). -/
def is_maximal_intersecting_perm_family {n : ℕ} (F : Finset (Equiv.Perm (Fin n))) : Prop := perm_agreement_closure F = F
