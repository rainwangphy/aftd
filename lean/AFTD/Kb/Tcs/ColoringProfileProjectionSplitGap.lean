import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionTangent

/-!
# coloring_profile_projection_split_gap

Topic: information   Node: 1a2da0201ccd

Provenance: helper lemma. OP-4256, IN-3233, toward coloring_profile_projection_adjacent and coloring_profile_nested_shared_optimum. Starting from arXiv:2612.27023 Theorem IV.13, arXiv:2612.29650 Theorem 11, and the OP-3937 vertex deletion method. A counterexample to sufficiency of the disjunction of the two unrestricted scalar tests. One step out of order violates the unit bound, though the adjacent affine grid passes. Use z=1000/1288001 and c=1+z/1000. The first grid binds at z, the second at zero and z. Round an exact rational linear optimizer in units of z/10⁷ and decrease two coordinates to retain feasibility. This makes no claim about realizability by a family. Experiments 90183, 90209 and 90214.

There is a scalar adjacent-slope example on sizes 9,9,1280 where the unrestricted simplex cubic takes a negative value and the twelve-variable linear test fails at the same trial. Use nominal singleton counts 2,6,1274, opposite-pair counts 1,5,2 and no core. In the linear test only x₁=x, y₁=y, U,K,C₁=a and C₂=C₃=b are used. The negative point is (4z,4z,1−17z). The tangent at (6z,6z,1274z) has nonnegative slopes and is nonnegative at the nominal singleton vector.
-/

open ColoringTerminalPlane in
set_option maxHeartbeats 2000000 in
theorem coloring_profile_projection_split_gap :
    ∃ z E A c x y U K a b : ℝ,
      let s := 9*z
      let u := 1280*z
      let P := 2*z
      let Q := 6*z
      let V := 1274*z
      let ε := 1-z
      0 < z ∧ 3*z ≤ 1 ∧ u < 1 ∧ 0 < E ∧ u+E < 1 ∧ 1 < c ∧
      (∀ j : ℕ, E+(j:ℝ)*z ≤ (1-s+(j:ℝ)*z)*(A+c*((j:ℝ)*z))) ∧
      (∀ j : ℕ, A+c*((j:ℝ)*z) ≤ (1-s+(j:ℝ)*z)*(1-u+(j:ℝ)*z)) ∧
      (1-s+z)*((1-s)*(1-u)+z) < E+z ∧
      0 ≤ 1-17*z ∧ slack s s u E (4*z) (4*z) (1-17*z) < 0 ∧
      P+Q+V+x ≤ 1 ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ U ∧ 0 ≤ K ∧ 0 ≤ a ∧ 0 ≤ b ∧ x+y ≤ E ∧
      U ≤ z*P+5*z*Q+2*z*V+z*x+P*y ∧
      a ≤ Q*V ∧ b ≤ P*V+(V+E/4)*x ∧ b ≤ P*Q+(Q+E/4)*x ∧
      K ≤ Q*b+V*b ∧ K ≤ P*a+V*b ∧ K ≤ P*a+Q*b ∧
      2*b+U+K ≤ ε*(E-x) ∧ a+b+U+K ≤ ε*(E-y) ∧
      2*b+U ≤ ε*(E-y) ∧ a+b+U ≤ ε*(E-x) ∧
      ε*(2*b+U)+K ≤ ε^2*(E-x) ∧ ε*(a+b+U)+K ≤ ε^2*(E-y) ∧
      (1-P)*(1-Q)*(1-V)-(1-P)*z-(1-Q)*(5*z)-(1-V)*(2*z) <
        U+K+(1-P)*(y+a)+(1-Q)*b+(1-V)*b+((1-Q)*(1-V)-z)*x ∧
      let g := slope s s u E Q Q V
      let i := slope u s s E V Q Q
      Q+Q+V ≤ 1 ∧ 0 ≤ g ∧ 0 ≤ i ∧
      0 ≤ intercept s s u E Q Q V + g*P + g*Q + i*V := by
  let z : ℝ := 1000/1288001
  let c := 1+z/1000
  let A := (1-9*z)*(1-1280*z)
  let E := (1-9*z+z)*(A+c*z)-z
  let d := z/10000000
  have zp : 0 < z := by norm_num [z]
  have cp : 0 < c := by norm_num [c,z]
  have small (j : ℕ) :
      E+(j:ℝ)*z ≤ (1-9*z+(j:ℝ)*z)*(A+c*((j:ℝ)*z)) := by
    by_cases j0 : j = 0
    · subst j; norm_num [E,A,c,z]
    have ht : z ≤ (j:ℝ)*z := le_mul_of_one_le_left zp.le
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr j0)
    have hb : 0 ≤ (1-9*z)*c+A+2*c*z-1 := by norm_num [A,c,z]
    unfold E
    linarith only [mul_nonneg (sub_nonneg.mpr ht) hb,
      mul_nonneg cp.le (sq_nonneg ((j:ℝ)*z-z))]
  have large (j : ℕ) :
      A+c*((j:ℝ)*z) ≤ (1-9*z+(j:ℝ)*z)*(1-1280*z+(j:ℝ)*z) := by
    by_cases j0 : j = 0
    · subst j; norm_num [A,c,z]
    have ht : z ≤ (j:ℝ)*z := le_mul_of_one_le_left zp.le
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr j0)
    have hb : 1-9*z+(1-1280*z)+z = c := by norm_num [c,z]
    unfold A
    linarith only [mul_nonneg (zp.le.trans ht) (sub_nonneg.mpr ht),
      congrArg (fun t : ℝ => t*((j:ℝ)*z)) hb]
  refine ⟨z,E,A,c,39463184*d,39432152*d,20122908*d,30982*d,18941193*d,337434*d,?_⟩
  dsimp only
  refine ⟨zp,?_,?_,?_,?_,?_,small,large,?_⟩
  all_goals norm_num [slack,intercept,ColoringTerminalPlane.slope,E,A,c,d,z]
