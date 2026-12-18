import AFTD.Prelude

/-!
# single_parity_check_code

Topic: information   Node: 01a150128938

Provenance: formalization of a published result. Source: arXiv:2612.27234 Section 3

For a field K and a natural number n, single_parity_check_code K n is the K-subspace of (Fin n → K) consisting of all vectors v such that the sum of the coordinates of v is 0.
-/

/-- The single-parity-check code of length n over a field K as a K-subspace of (Fin n → K). -/
def single_parity_check_code (K : Type*) [Field K] (n : ℕ) : Subspace K (Fin n → K) := {
  carrier := { v | ∑ i : Fin n, v i = 0 }
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change ∑ i, (a i + b i) = 0
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  smul_mem' := by
    intro c x hx
    change ∑ i, c * x i = 0
    rw [← Finset.mul_sum, hx, mul_zero]
}
