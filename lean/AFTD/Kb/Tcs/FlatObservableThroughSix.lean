import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableEvenRankObstruction
import AFTD.Kb.Tcs.FlatObservableCubicBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# flat_observable_through_six

Topic: quantum   Node: b191c41b2461

Provenance: original. Related work: OP-4066, arXiv:2610.36076, Theorem 2 for the discrete setting. Combine the even rank obstruction with the cubic bound.

Let A be m traceless Hermitian complex r by r matrices with trace(A i times A j) equal to the Kronecker delta. Suppose c is a positive real number and for every complex column x of length r the sum over i of (xᴴ A i x)² equals c times (xᴴ x)². For natural numbers 2 ≤ r ≤ 6 and m ≥ 1, r(r+1)² ≤ (m+r+1)².
-/

theorem flat_observable_through_six {r m : ℕ} (hr : 2 ≤ r) (hs : r ≤ 6) (hm : 1 ≤ m)
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (p : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2) :
    r*(r+1)^2 ≤ (m+r+1)^2 := by
  have q := (flat_observable_cubic_bound hr hm A ha ht hg hf).1
  have hne : r=6 → m≠10 := by
    intro v u
    subst r m
    have e := flat_observable_even_rank_obstruction hr (by decide) (by decide) A c p ha ht hg hf
    norm_num at e
  by_cases hl : 11 ≤ m
  · interval_cases r <;> nlinarith
  · have hlt : m ≤ 10 := by omega
    interval_cases r <;> interval_cases m <;> first | decide | omega | exact False.elim (hne rfl rfl)
