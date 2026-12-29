import AFTD.Prelude

/-!
# coloring_profile_projection_forward_gap

Topic: information   Node: 648f94087223

Provenance: helper lemma. OP-4256, IN-3233, toward coloring_profile_projection_adjacent and coloring_profile_nested_shared_optimum. Starting from arXiv:2612.27023 Theorem IV.13, arXiv:2612.29650 Theorem 11, and the OP-3937 vertex deletion method. Obstruction to relying on only the three forward cuts, independent of realizability by actual old rows. Use z=3/25 and small charge x=1/1000 at the tight common load. All three forward cuts are tight and the second reverse cut fails. Experiment 89961.

There exist real z>0, E>0, A, L=1−5z, c>1 with 5z<1 satisfying the two adjacent grid tests for sizes 3,4,5. The test at the first positive load with the unit-slope zero-load pair budget fails. There are x>0, e≥0, C>0 with C≤(3z)(4z), e+x=E, 0≤(1−z)(E−e−x)<C≤(1−z)(E−e), and (1−2z−x)(1−3z)(1−4z)+9/12500000=(1−2z−x)C+z+e. Thus with common length z, no pair letters and singleton lengths 2z,3z,4z, the scalar forward inequalities allow a violation excluded by a reverse inequality.
-/

set_option maxHeartbeats 800000 in
theorem coloring_profile_projection_forward_gap :
    ∃ z E A L c x e C : ℝ,
      0 < z ∧ 5*z < 1 ∧ 0 < E ∧ L = 1-5*z ∧ 1 < c ∧
      (∀ j : ℕ, j ≤ 3 → E+(j:ℝ)*z ≤ (1-3*z+(j:ℝ)*z)*(A+c*((j:ℝ)*z))) ∧
      (∀ j : ℕ, j ≤ 4 → A+c*((j:ℝ)*z) ≤ (1-4*z+(j:ℝ)*z)*(L+(j:ℝ)*z)) ∧
      (1-3*z+z)*((1-4*z)*(1-5*z)+z) < E+z ∧
      0 < x ∧ 0 ≤ e ∧ 0 < C ∧ C ≤ (3*z)*(4*z) ∧ e+x=E ∧
      0 ≤ (1-z)*(E-e-x) ∧ C ≤ (1-z)*(E-e) ∧ (1-z)*(E-e-x) < C ∧
      (1-2*z-x)*(1-3*z)*(1-4*z) + 9/12500000 = (1-2*z-x)*C+z+e := by
  refine ⟨3/25,2077/15625,26/125,2/5,26/25,1/1000,2077/15625-1/1000,11/12500,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | (intro j hj; interval_cases j <;> norm_num) | norm_num
