import AFTD.Prelude

/-!
# odd_prime_sparse_sum

Topic: graphs   Node: fb3cf27eaff5

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. The normalized model tests the cofactor demands of two prime groups at every scale.

Let S be a finite set of naturals in which any two elements p < q satisfy 2p < q. For each positive natural k bounding S from below, the sum of 1/p over S is at most 2/k.
-/

open Finset in
theorem odd_prime_sparse_sum (S : Finset ℕ)
    (gap : ∀ p ∈ S, ∀ q ∈ S, p < q → 2 * p < q) :
    ∀ k : ℕ, 0 < k → (∀ p ∈ S, k ≤ p) →
      (∑ p ∈ S, (1 : ℝ) / p) ≤ 2 / (k : ℝ) := by
  revert gap
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro gap k hk hle
    by_cases hn : S.Nonempty
    · let p := S.min' hn
      have hp : p ∈ S := S.min'_mem hn
      have hkp := hle p hp
      have hp0 := hk.trans_le hkp
      have hg : ∀ i ∈ S.erase p, ∀ j ∈ S.erase p, i < j → 2 * i < j :=
        fun i hi j hj => gap i (mem_erase.mp hi).2 j (mem_erase.mp hj).2
      have hl : ∀ q ∈ S.erase p, 2 * p ≤ q := by
        intro q hq
        obtain ⟨hne, hqS⟩ := mem_erase.mp hq
        have hpq : p ≤ q := S.min'_le q hqS
        exact (gap p hp q hqS (lt_of_le_of_ne hpq hne.symm)).le
      have htail := ih (S.erase p) (erase_ssubset hp) hg (2 * p) (by omega) hl
      have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
      have hpr : 0 < (p : ℝ) := by exact_mod_cast hp0
      calc
        _ = 1 / (p : ℝ) + ∑ q ∈ S.erase p, (1 : ℝ) / q :=
          (add_sum_erase S (fun q => (1 : ℝ) / q) hp).symm
        _ ≤ 1 / (p : ℝ) + 2 / ((2 * p : ℕ) : ℝ) := add_le_add le_rfl htail
        _ = 2 / (p : ℝ) := by push_cast; field_simp; ring
        _ ≤ 2 / (k : ℝ) := by
          apply (div_le_div_iff₀ hpr hkr).mpr
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hkp) (by norm_num)
    · rw [not_nonempty_iff_eq_empty.mp hn, sum_empty]
      positivity
