import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableCubicBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# flat_observable_square_divisible_bound

Topic: quantum   Node: bb323ea51793

Provenance: helper lemma. Square dimension consequence of the cubic bound for OP-4066.

Let A be m traceless Hermitian complex r by r matrices with trace(A i times A j) equal to the Kronecker delta. Suppose that for some real c, for every complex column x of length r the sum over i of (xᴴ A i x)² equals c times (xᴴ x)². For natural r ≥ 2 and m ≥ 1, if r = s² for a natural s and r+1 divides m, then r(r+1)² ≤ (m+r+1)².
-/

open scoped Matrix

theorem flat_observable_square_divisible_bound {r m s : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    (hs : r = s^2) (hd : r+1 ∣ m) {c : ℝ}
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((xᴴ * A i * x) () ())^2 =
      (c:ℂ) * ((xᴴ * x) () ())^2) :
    r*(r+1)^2 ≤ (m+r+1)^2 := by
  have h := (flat_observable_cubic_bound hr hm A ha ht hg hf).1
  obtain ⟨t,he⟩ := hd
  rw [he] at h ⊢
  have h' : r ≤ t^2 + 3*t := by
    apply le_of_mul_le_mul_right _ (show 0 < (r+1)^2 by positivity)
    refine h.trans_eq ?_
    ring
  have le : s ≤ t+1 := by
    by_contra! hn
    have l : (t+2)^2 ≤ s^2 := Nat.pow_le_pow_left hn 2
    nlinarith
  calc
    _ = (s*(r+1))^2 := by rw [mul_pow,← hs]
    _ ≤ ((t+1)*(r+1))^2 := by gcongr
    _ = _ := by ring
