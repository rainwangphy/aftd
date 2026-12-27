import AFTD.Prelude

/-!
# balanced_chain_vc_sample_length

Topic: combinatorics   Node: 7f83d0402b86

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, on the size question in Section 7 of arXiv:2612.39219.

For any natural r and C there is a positive length l at which the number of ways to select r+1 indices from r+1+l dominates C times (2(r+1+l)+1)^r.
-/

theorem balanced_chain_vc_sample_length (r C : ℕ) :
    ∃ l : ℕ, 0 < l ∧ C * (2*(r+1+l)+1)^r ≤ (r+1+l).choose (r+1) := by
  let k := r+1
  let l := k + k.factorial * C * 4^r
  have kl : k ≤ l := by unfold l; omega
  refine ⟨l,by omega,?_⟩
  have hg := Nat.pow_sub_le_descFactorial (k+l) k
  rw [show k+l+1-k = l+1 by omega,Nat.descFactorial_eq_factorial_mul_choose] at hg
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos k)
  calc
    k.factorial * (C * (2*(k+l)+1)^r) ≤ k.factorial * (C * (4*(l+1))^r) := by gcongr; omega
    _ = (k.factorial * C * 4^r) * (l+1)^r := by rw [mul_pow]; ring
    _ ≤ (l+1) * (l+1)^r := Nat.mul_le_mul_right _ (by unfold l; omega)
    _ = (l+1)^k := by rw [show k = r+1 from rfl,pow_succ,mul_comm]
    _ ≤ k.factorial * (k+l).choose k := hg
