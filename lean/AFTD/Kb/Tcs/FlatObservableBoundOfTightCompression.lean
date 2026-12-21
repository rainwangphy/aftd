import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableScalarCompressionBound

/-!
# flat_observable_bound_of_tight_compression

Topic: quantum   Node: 1c6800882a2c

Provenance: helper lemma. OP-4066. Arithmetic step from the scalar compression bound to the ovoid bound.

Let r and m be natural numbers. Let A be m traceless Hermitian complex r by r matrices with trace(A i times A j) equal to the Kronecker delta. Suppose that for some positive real c, for every complex column x of length r the sum over i of (xᴴ A i x)² equals c times (xᴴ x)². Suppose r is at least two and k is a positive integer. Let P be a Hermitian r by r complex matrix with P²=P and trace k. Suppose for each i that P times A i times P equals a times P for some complex scalar a depending on i. If k(m+r+1)=r(r+1), then r(r+1)² ≤ (m+r+1)².
-/

theorem flat_observable_bound_of_tight_compression {r m k : ℕ} (hr : 2 ≤ r) (hk : 0 < k)
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (hc : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (P : Matrix (Fin r) (Fin r) ℂ) (ph : P.IsHermitian) (pp : P * P = P) (pk : P.trace = k)
    (hp : ∀ i, ∃ a : ℂ, P * A i * P = a • P)
    (hs : k*(m+r+1)=r*(r+1)) :
    r*(r+1)^2 ≤ (m+r+1)^2 := by
  have h := (flat_observable_scalar_compression_bound hr hk A c hc ha ht hg hf P ph pp pk hp).1
  apply le_of_mul_le_mul_left _ (show 0 < r by omega)
  calc
    r * (r*(r+1)^2) = (r*(r+1))^2 := by ring
    _ = k^2*(m+r+1)^2 := by rw [← hs,mul_pow]
    _ ≤ r*(m+r+1)^2 := Nat.mul_le_mul_right _ h
