import AFTD.Prelude
import AFTD.Kb.Tcs.OddLabelAnchors

/-!
# odd_label_anchors_common

Topic: graphs   Node: 04c5d0fb1d32

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. Transfer from odd labels to initial labels by divisibility.

For distinct indices with noncoprime odd labels, some prime r with 3r < 2n contributes a r to both anchor sets.
-/

theorem odd_label_anchors_common {n : ℕ} (a : ℕ → ℕ) {i j : Fin n}
    (hij : i ≠ j) (h : ¬ Nat.Coprime (2 * i.val + 1) (2 * j.val + 1)) :
    ∃ r : ℕ, r.Prime ∧ 3 * r < 2 * n ∧
      a r ∈ odd_label_anchors a i ∧ a r ∈ odd_label_anchors a j := by
  obtain ⟨r, hr, hi, hj⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have key (k : Fin n) (hk : r ∣ 2*k.val+1) (hle : 2*n ≤ 3*r) :
      2*k.val+1 = r := by
    obtain ⟨m, hm⟩ := hk
    have hlt : m < 3 := by
      by_contra! hm'
      have hmul := Nat.mul_le_mul_left r hm'
      rw [Nat.mul_comm r 3] at hmul
      omega
    have ho : Odd (r*m) := ⟨k.val, hm.symm⟩
    obtain ⟨a, ha⟩ := (Nat.odd_mul.mp ho).2
    rw [hm, show m = 1 by omega, mul_one]
  have hlt : 3*r < 2*n := by
    by_contra! hle
    have := key i hi hle
    have := key j hj hle
    omega
  refine ⟨r, hr, hlt, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr
      ⟨hr.mem_primeFactors hi (by omega), hlt⟩, rfl⟩
  · exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr
      ⟨hr.mem_primeFactors hj (by omega), hlt⟩, rfl⟩
