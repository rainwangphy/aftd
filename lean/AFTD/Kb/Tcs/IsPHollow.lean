import AFTD.Prelude

/-!
# is_p_hollow

Topic: combinatorics   Node: 37b3d6c67793

Provenance: formalization of a published result. Source: scout/2612-26343-rational-descent-and-prime-spectra-for-hollow-configuration.md:166-172

Given an explicit natural number p, an implicit dimension t, and a finite subset S of (Fin t → ZMod p) (represented as a Finset), S is p-hollow if for every sequence x : Fin p → (Fin t → ZMod p) whose terms lie in S, if the sum ∑ i, x i = 0, then x i = x j for all i, j.
-/

/-- A finite subset S of (Z/pZ)^t is p-hollow if every sequence of p elements from S summing to zero is constant. -/
def is_p_hollow (p : ℕ) {t : ℕ} (S : Finset (Fin t → ZMod p)) : Prop := ∀ x : Fin p → (Fin t → ZMod p), (∀ i, x i ∈ S) → ∑ i, x i = 0 → ∀ i j, x i = x j
