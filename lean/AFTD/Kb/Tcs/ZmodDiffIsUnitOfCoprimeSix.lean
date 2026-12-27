import AFTD.Prelude

/-!
# zmod_diff_isUnit_of_coprime_six

Topic: combinatorics   Node: 386f9119dea6

Provenance: helper lemma. scout/2612-40199-a-lower-bound-for-the-existence-of-oa-3-5-v.md:177-181

For any integer n ≥ 5 with gcd(n, 6) = 1, the difference between any two distinct evaluation points in {0, 1, 2, 3, 4} is invertible in ZMod n.
-/

lemma zmod_diff_isUnit_of_coprime_six_lt (n : ℕ) (hcop : n.Coprime 6)
    (i j : Fin 5) (h : j < i) :
    IsUnit ((i.val : ZMod n) - (j.val : ZMod n)) := by
  have hle : j.val ≤ i.val := le_of_lt h
  rw [← Nat.cast_sub hle]
  rw [ZMod.isUnit_iff_coprime]
  have hdiff : i.val - j.val = 1 ∨ i.val - j.val = 2 ∨ i.val - j.val = 3 ∨ i.val - j.val = 4 := by
    have hi := i.is_lt
    have hj := j.is_lt
    omega
  rcases hdiff with hd | hd | hd | hd
  · rw [hd]
    exact Nat.coprime_one_left n
  · rw [hd]
    exact (hcop.coprime_dvd_right (by decide : 2 ∣ 6)).symm
  · rw [hd]
    exact (hcop.coprime_dvd_right (by decide : 3 ∣ 6)).symm
  · rw [hd]
    have h2 : Nat.Coprime 2 n := (hcop.coprime_dvd_right (by decide : 2 ∣ 6)).symm
    have : (4 : ℕ) = 2 ^ 2 := rfl
    rw [this]
    exact (Nat.coprime_pow_left_iff (by decide : 0 < 2) 2 n).mpr h2

/-- Differences of distinct indices in Fin 5 are units in ZMod n when n ≥ 5 and gcd(n, 6) = 1. -/
theorem zmod_diff_isUnit_of_coprime_six (n : ℕ) (hn : 5 ≤ n) (hcop : n.Coprime 6)
    (i j : Fin 5) (hij : i ≠ j) :
    IsUnit ((i.val : ZMod n) - (j.val : ZMod n)) := by
  have _ := hn
  rcases lt_or_gt_of_ne hij with h | h
  · rw [← neg_sub, IsUnit.neg_iff]
    exact zmod_diff_isUnit_of_coprime_six_lt n hcop j i h
  · exact zmod_diff_isUnit_of_coprime_six_lt n hcop i j h
