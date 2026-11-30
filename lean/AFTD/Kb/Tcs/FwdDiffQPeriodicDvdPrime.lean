import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# fwdDiff_q_periodic_dvd_prime

Topic: circuits   Node: d4c4ee155ee0

Provenance: helper lemma. arXiv:2611.32163 Lemma 9

Let p be prime, e ≥ 1, q = p^e, and f : ℤ → ℤ be a q-periodic function. For every integer z, the q-th forward difference ((Δ_[1]^[q] f) z) is divisible by p.
-/

/-- For a prime power q = p^e with e ≥ 1 and any q-periodic integer function f, the q-th forward difference (Δ^[q] f)(z) is divisible by p for all integers z. -/
theorem fwdDiff_q_periodic_dvd_prime
    (p e q : ℕ) (hp : Nat.Prime p) (he : 1 ≤ e) (hq : q = p ^ e)
    (f : ℤ → ℤ) (hf : ∀ z : ℤ, f (z + q) = f z) (z : ℤ) :
    (p : ℤ) ∣ ((fwdDiff (1 : ℤ))^[q] f) z := by
  have _he := he
  have hq_pos : 1 ≤ q := by
    subst hq
    exact Nat.one_le_pow e p hp.pos
  let g : ℕ → ℤ := fun k ↦ (q.choose k : ℕ) • (fwdDiff (1 : ℤ))^[k] f z
  have h_shift : f (z + (q : ℕ) • (1 : ℤ)) = ∑ k ∈ Finset.range (q + 1), g k :=
    shift_eq_sum_fwdDiff_iter (1 : ℤ) f q z
  have h_lhs : f (z + (q : ℕ) • (1 : ℤ)) = f z := by
    have : z + (q : ℕ) • (1 : ℤ) = z + q := by simp
    rw [this, hf]
  have h_split : ∑ k ∈ Finset.range (q + 1), g k =
      (∑ k ∈ Finset.range (q - 1), g (k + 1)) + g 0 + g q := by
    rw [Finset.sum_range_succ]
    have hq1 : q = (q - 1) + 1 := (Nat.sub_add_cancel hq_pos).symm
    nth_rw 1 [hq1]
    rw [Finset.sum_range_succ']
  have h_g0 : g 0 = f z := by
    dsimp [g]
    simp
  have h_gq : g q = ((fwdDiff (1 : ℤ))^[q] f) z := by
    dsimp [g]
    simp
  have h_sum_eq : f z = (∑ k ∈ Finset.range (q - 1), g (k + 1)) + f z + ((fwdDiff (1 : ℤ))^[q] f) z := by
    calc
      f z = f (z + (q : ℕ) • (1 : ℤ)) := h_lhs.symm
      _ = ∑ k ∈ Finset.range (q + 1), g k := h_shift
      _ = (∑ k ∈ Finset.range (q - 1), g (k + 1)) + g 0 + g q := h_split
      _ = (∑ k ∈ Finset.range (q - 1), g (k + 1)) + f z + ((fwdDiff (1 : ℤ))^[q] f) z := by
        rw [h_g0, h_gq]
  have h_iter : ((fwdDiff (1 : ℤ))^[q] f) z = - ∑ k ∈ Finset.range (q - 1), g (k + 1) := by
    linarith
  rw [h_iter, dvd_neg]
  apply Finset.dvd_sum
  intro k hk
  have hk_lt : k < q - 1 := Finset.mem_range.mp hk
  have h_ne_zero : k + 1 ≠ 0 := Nat.succ_ne_zero k
  have h_ne_q : k + 1 ≠ p ^ e := by omega
  have hdvd : p ∣ (p ^ e).choose (k + 1) := Nat.Prime.dvd_choose_pow hp h_ne_zero h_ne_q
  rw [← hq] at hdvd
  have hdvd_int : (p : ℤ) ∣ (q.choose (k + 1) : ℤ) := Int.ofNat_dvd.mpr hdvd
  change (p : ℤ) ∣ (q.choose (k + 1) : ℕ) • (fwdDiff (1 : ℤ))^[k + 1] f z
  rw [nsmul_eq_mul]
  exact dvd_mul_of_dvd_left hdvd_int _
