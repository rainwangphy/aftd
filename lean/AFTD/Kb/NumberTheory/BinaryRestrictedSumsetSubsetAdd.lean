import AFTD.Prelude
import AFTD.Kb.NumberTheory.BinaryRestrictedSumset

/-!
# binary_restricted_sumset_subset_add

Topic: elementary_number_theory   Node: 2e4b8ebad730

Provenance: helper lemma. arXiv:2612.06900

The binary restricted sumset $A \mathbin{\widehat{+}} B$ of two finite subsets $A$ and $B$ of an additive commutative monoid is contained in their sumset $A + B$.
-/

open scoped Pointwise in
/-- The binary restricted sumset of A and B is contained in A + B. -/
theorem binary_restricted_sumset_subset_add {G : Type*} [AddCommMonoid G] [DecidableEq G] (A B : Finset G) :
    binary_restricted_sumset A B ⊆ A + B := by
  intro x hx
  simp only [binary_restricted_sumset, Finset.mem_image, Finset.mem_filter] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  simp only [Finset.mem_product] at hp
  obtain ⟨⟨hpA, hpB⟩, hne⟩ := hp
  rw [Finset.mem_add]
  exact ⟨p.1, hpA, p.2, hpB, rfl⟩
