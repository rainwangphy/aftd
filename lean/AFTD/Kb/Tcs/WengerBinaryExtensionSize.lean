import AFTD.Prelude

/-!
# wenger_binary_extension_size

Topic: graphs   Node: 879d62f623a9

Provenance: helper lemma. OP-4398, IN-3355 and IN-3367. Characteristic-two cell construction after arXiv:2612.38329, Conjecture 1, Theorems 1.1 and 1.2. Scale choice adapted from wenger_extension_size.

Given natural numbers q,n,d,m,k with m positive, q at most eight times 2 to the power d, and q to the power n+1 equal to 256 times m times 2 to the power d and at least 65536, assume k lies between the maximum of q to the power n and 3072 and q to the power n+1 inclusive. Some natural j at most d gives M=m times 2 to the power j at least 256 and 6M at most k at most 256M.
-/

theorem wenger_binary_extension_size (q n d m k : ℕ) (hm : 0 < m) (hd : q ≤ 2^d*8)
    (hc : m*2^d*256=q^(n+1)) (ht : 65536 ≤ q^(n+1)) (hk : q^n ≤ k)
    (hs : 3072 ≤ k) (hu : k ≤ q^(n+1)) :
    ∃ j ≤ d, 256 ≤ m*2^j ∧ (m*2^j)*6 ≤ k ∧ k ≤ (m*2^j)*256 := by
  have top : 256 ≤ m*2^d := by
    have cap : 65536 ≤ m*2^d*256 := ht.trans_eq hc.symm
    omega
  let M (j : ℕ) := m*2^j
  have last : 256 ≤ M d ∧ k ≤ M d*256 := ⟨top,hu.trans_eq hc.symm⟩
  have hex : ∃ j, 256 ≤ M j ∧ k ≤ M j*256 := ⟨d,last⟩
  let j := Nat.find hex
  have hj : 256 ≤ M j ∧ k ≤ M j*256 := Nat.find_spec hex
  refine ⟨j,Nat.find_min' hex last,hj.1,?_,hj.2⟩
  change M j*6 ≤ k
  by_cases hz : j = 0
  · have base : 0 < m*6 ∧ m*6 ≤ q^n := by
      refine ⟨Nat.mul_pos hm (by decide),?_⟩
      apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^d by positivity)
      have cap : m*2^d*256 ≤ q^n*2^d*8 := by
        rw [hc,pow_succ,mul_assoc (q^n)]
        exact Nat.mul_le_mul_left _ hd
      rw [mul_right_comm m 6 (2^d)]
      omega
    simpa only [hz,M,pow_zero,mul_one] using base.2.trans hk
  have prev : ¬ (256 ≤ M (j-1) ∧ k ≤ M (j-1)*256) :=
    Nat.find_min hex (show j-1 < j by omega)
  have step : M j = M (j-1)*2 := by
    calc
      M j = M (j-1+1) := congrArg M (show j=j-1+1 by omega)
      _ = M (j-1)*2 := by unfold M; rw [pow_succ,mul_assoc]
  rw [step]
  omega
