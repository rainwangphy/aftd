import AFTD.Prelude

/-!
# coloring_profile_order_coarse_gap

Topic: information   Node: 0c7e3bf7e85e

Provenance: original. Related work: OP-4256, IN-3087. Prescribed unequal channel sizes, toward coloring_profile_nested_shared_optimum. Growth formula from arXiv:2612.27023 Theorem IV.13, bounded-size regime in arXiv:2612.29650 Theorem 11. Reuse the row deletion at a first zero from OP-3937 and the three-row integer exchange from OP-4256. Exact scalar obstruction from experiment 85212. In the symmetric seven-row example with one letter on each pair of rows and three private letters per row, using just the largest remaining clique in each deletion term gives this recursion. Check the common-core grid and all six steps in rational arithmetic. This tests only the weaker numerical bound.

In the rationals let z=100000/2356904. All ten common-load values (1−(9−j)z)^7−jz for natural j from 0 to 9 are strictly positive. Yet starting at 1−9z and iterating the given function CoarseColor.step z k in increasing order k=1,2,3,4,5,6 gives a strictly negative rational. Let p=(9−k)z, m=kz, d=7z if k>1 and zero otherwise, b=6z if k>2 and zero otherwise. Replace E by (1−p)(E−k(k−1)z²(1−b)/2)−pm(1−d).
-/

namespace CoarseColor
def step (z : ℚ) (k : ℕ) (E : ℚ) : ℚ :=
  let p := (9-(k:ℚ))*z
  let m := (k:ℚ)*z
  let d := if 1 < k then 7*z else 0
  let b := if 2 < k then 6*z else 0
  (1-p)*(E-(((k:ℚ)*((k:ℚ)-1))/2)*z^2*(1-b))-p*m*(1-d)
end CoarseColor

open Finset in
theorem coloring_profile_order_coarse_gap :
    let z := (100000:ℚ)/2356904
    (∀ j : ℕ, j ≤ 9 → 0 < (1-(9-(j:ℚ))*z)^7-(j:ℚ)*z) ∧
    CoarseColor.step z 6 (CoarseColor.step z 5 (CoarseColor.step z 4 (CoarseColor.step z 3 (CoarseColor.step z 2 (CoarseColor.step z 1 (1-9*z)))))) < 0 := by
  dsimp only
  constructor
  · intro j hj
    interval_cases j <;> norm_num
  · norm_num [CoarseColor.step]
