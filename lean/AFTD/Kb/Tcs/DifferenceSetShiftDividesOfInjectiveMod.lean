import AFTD.Prelude

/-!
# difference_set_shift_divides_of_injective_mod

Topic: combinatorics   Node: a70a00a0ea24

Provenance: helper lemma. arXiv:2612.07668 Theorem 11

Let t and M be natural numbers with M > 0, and let s be an integer. If S is a nonempty subset of ZMod ((t + 1) * M) on which reduction modulo M is injective, and S is closed under translation by (s - 1) • M, then t + 1 divides s - 1.
-/

/-- If S in ZMod ((t + 1) * M) has injective reduction modulo M and is invariant under shift by (s - 1) * M, then t + 1 divides s - 1. -/
theorem difference_set_shift_divides_of_injective_mod
    {t M : ℕ} (hM : 0 < M) (s : ℤ)
    (S : Finset (ZMod ((t + 1) * M))) (hS : S.Nonempty)
    (hinj : ∀ x ∈ S, ∀ y ∈ S,
      ZMod.castHom (dvd_mul_left M (t + 1)) (ZMod M) x =
      ZMod.castHom (dvd_mul_left M (t + 1)) (ZMod M) y → x = y)
    (hshift : ∀ x ∈ S, x + (s - 1) • (M : ZMod ((t + 1) * M)) ∈ S) :
    (t : ℤ) + 1 ∣ s - 1 := by
  obtain ⟨x, hx⟩ := hS
  let N := (t + 1) * M
  let z : ZMod N := (s - 1) • (M : ZMod N)
  have hzmem : x + z ∈ S := by
    simpa [N, z] using hshift x hx
  have hcast : ZMod.castHom (dvd_mul_left M (t + 1)) (ZMod M) (x + z) =
      ZMod.castHom (dvd_mul_left M (t + 1)) (ZMod M) x := by
    simp [z, N]
  have hEq : x + z = x := hinj (x + z) hzmem x hx hcast
  have hz : z = 0 := by
    simpa using hEq
  have hzcast : (((s - 1) * (M : ℤ) : ℤ) : ZMod N) = 0 := by
    simpa [z, N, zsmul_eq_mul, Int.cast_mul] using hz
  have hdvd : ((N : ℕ) : ℤ) ∣ (s - 1) * (M : ℤ) := by
    simpa [N] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd ((s - 1) * (M : ℤ)) N).mp (by
        simpa [N] using hzcast)
  have hNcast : ((N : ℕ) : ℤ) = ((t : ℤ) + 1) * (M : ℤ) := by
    simp [N]
  rw [hNcast] at hdvd
  exact Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast (Nat.ne_of_gt hM)) hdvd
