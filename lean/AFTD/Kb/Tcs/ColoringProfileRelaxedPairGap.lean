import AFTD.Prelude
import AFTD.Tactic.NumBounds

/-!
# coloring_profile_relaxed_pair_gap

Topic: information   Node: 1cbdcef485ad

Provenance: helper lemma. Scalar certificate for coloring_profile_shared_budget toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14. Continuous relaxation counterexample suggested by experiment 71346. The pair load is not integral and the example does not refute OP-3937.

There exists z>0 with 5z<1 and kz ≤ (1−(5−k)z)^5 for every natural k<5. Put X=11z, a=22z/5, y=11z/10, s=1−5z and d=X−2a+y. Then d>0, z ≤ y ≤ a ≤ 5z, X(2/a)=5, X(2/y)=20, X>1 and X(1−exp(−d))/(d(s+a)^2)>1. This is an obstruction to a continuous relaxation of the row and pair constraints.
-/

theorem coloring_profile_relaxed_pair_gap :
    ∃ z : ℝ, 0 < z ∧ 5*z < 1 ∧
      (∀ k : ℕ, k < 5 → (k : ℝ)*z ≤ (1-(5-(k : ℝ))*z)^5) ∧
      let X := 11*z
      let a := 22*z/5
      let y := 11*z/10
      let s := 1-5*z
      let d := X-2*a+y
      0 < d ∧ z ≤ y ∧ y ≤ a ∧ a ≤ 5*z ∧
      X*(2/a) = 5 ∧ X*(2/y) = 20 ∧ 1 < X ∧
      1 < X*((1-Real.exp (-d))/d)/(s+a)^2 := by
  refine ⟨941507/10000000,by norm_num,by norm_num,?_,?_⟩
  · intro k hk
    interval_cases k <;> norm_num
  dsimp only
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num,?_⟩
  num_ineq
