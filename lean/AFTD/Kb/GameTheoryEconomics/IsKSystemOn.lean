import AFTD.Prelude

/-!
# is_k_system_on

Topic: mechanism_design   Node: 20b931ef3733

Provenance: formalization of a published result. Source: arXiv:2612.01278, Section 4 (k-system instances: for each subset S of E, the bases of S do not differ in size by a factor greater than k). Here k is any real number.

Definition. With U : Type* implicit, is_k_system_on takes, in this order, Indep : Finset U → Prop, k : ℝ and E : Finset U, and returns the Prop: for every S : Finset U with S ⊆ E and all B₁ B₂ : Finset U, if B₁ is a base of S and B₂ is a base of S, then (B₁.card : ℝ) ≤ k * (B₂.card : ℝ). Here 'B is a base of S' is spelled out as the conjunction B ⊆ S ∧ Indep B ∧ ∀ B' : Finset U, B' ⊆ S → Indep B' → B ⊆ B' → B' = B (an inclusion-maximal independent subset of S).
-/

def is_k_system_on {U : Type*} (Indep : Finset U → Prop) (k : ℝ) (E : Finset U) : Prop := ∀ S : Finset U, S ⊆ E → ∀ B₁ B₂ : Finset U, (B₁ ⊆ S ∧ Indep B₁ ∧ ∀ B' : Finset U, B' ⊆ S → Indep B' → B₁ ⊆ B' → B' = B₁) → (B₂ ⊆ S ∧ Indep B₂ ∧ ∀ B' : Finset U, B' ⊆ S → Indep B' → B₂ ⊆ B' → B' = B₂) → (B₁.card : ℝ) ≤ k * (B₂.card : ℝ)
