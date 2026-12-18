import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# sample_compression_matching_degree_bound

Topic: learning   Node: 35a592bb4038

Provenance: helper lemma. arXiv:2612.25653 Proposition 11 -- Length-Sensitive Sample Compression for Finite VC Classes

For any nonnegative integers k and b with k + b > 0 and M = 2 * ⌈3(3k+b)/4⌉, the product 2^b * 5^M is at most 8^(M - k).
-/

/-- Right-degree inequality for Hall's matching condition: 2^b * 5^M ≤ 8^(M - k). -/
lemma sample_compression_matching_degree_bound (k b : ℕ) (hkb : 0 < k + b) :
    let M := 2 * ((3 * (3 * k + b)) ⌈/⌉ 4)
    2 ^ b * 5 ^ M ≤ 8 ^ (M - k) := by
  have _ := hkb
  intro M
  have h_ceil := @le_smul_ceilDiv ℕ ℕ _ _ _ _ _ _ 4 (3 * (3 * k + b)) (by decide)
  rw [nsmul_eq_mul] at h_ceil
  have hM : 3 * (3 * k + b) ≤ 2 * M := by
    dsimp [M]
    linarith
  have hk : k ≤ M := by omega
  have h_cubes : (2 ^ (3 * k + b) * 5 ^ M) ^ 3 ≤ (8 ^ M) ^ 3 := by
    rw [mul_pow]
    have h1 : (2 ^ (3 * k + b)) ^ 3 = 2 ^ (3 * (3 * k + b)) := by
      rw [← pow_mul, mul_comm]
    have h2 : (5 ^ M) ^ 3 = 125 ^ M := by
      rw [← pow_mul, mul_comm M 3, pow_mul]
      rfl
    have h3 : (8 ^ M) ^ 3 = 512 ^ M := by
      rw [← pow_mul, mul_comm M 3, pow_mul]
      rfl
    rw [h1, h2, h3]
    have h4 : 2 ^ (3 * (3 * k + b)) ≤ 2 ^ (2 * M) := Nat.pow_le_pow_right (by decide) hM
    have h5 : 2 ^ (2 * M) = 4 ^ M := by rw [pow_mul]; rfl
    have h6 : 2 ^ (3 * (3 * k + b)) * 125 ^ M ≤ 4 ^ M * 125 ^ M := by
      rw [← h5]
      exact Nat.mul_le_mul_right (125 ^ M) h4
    have h7 : 4 ^ M * 125 ^ M = 500 ^ M := by rw [← mul_pow]; rfl
    have h8 : 500 ^ M ≤ 512 ^ M := Nat.pow_le_pow_left (by decide) M
    linarith
  have h_base : 2 ^ (3 * k + b) * 5 ^ M ≤ 8 ^ M := by
    rwa [Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)] at h_cubes
  have h_id1 : 2 ^ (3 * k + b) * 5 ^ M = 8 ^ k * (2 ^ b * 5 ^ M) := by
    rw [pow_add, pow_mul]
    ring
  have h_id2 : 8 ^ M = 8 ^ k * 8 ^ (M - k) := by
    rw [← pow_add, add_comm, Nat.sub_add_cancel hk]
  rw [h_id1, h_id2] at h_base
  exact Nat.le_of_mul_le_mul_left h_base (by positivity)
