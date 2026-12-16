import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainRoundedTrialCarriers

/-!
# cradle_trial_window_location

Topic: classical_mechanics   Node: 443a9257ffae

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Multiply the two frequency coordinates by n and compare S/n with 1/2 and 2. Since J/M≥1 the shift loses at most one hundredth and j≥10^7. Use positive denominators to clear the displayed divisions.

Let 1≤M≤J, n≥1, n/2≤S≤2n. Given 10⁷J/M≤j≤MJ/10⁷ and j/10≤nx≤200000j with |n(y−x)|≤1/100, the old point x lies in [0,MJ/S], the shifted point y in [4J/(SM),MJ/(4S)], and |S(y−x)|≤1.
-/

open Finset

theorem cradle_trial_window_location {n S J M x y j : ℝ}
    (pn : 1 ≤ n) (ps : n/2 ≤ S) (hs : S ≤ 2*n) (pj : 1 ≤ J)
    (pm : 1 ≤ M) (mj : M ≤ J) (il : 10^7*J/M ≤ j) (ih : j ≤ M*J/10^7)
    (lo : j/10 ≤ n*x) (hi : n*x ≤ 200000*j) (small : |n*(y-x)| ≤ 1/100) :
    0 ≤ x ∧ x ≤ M*(J/S) ∧ 4*(J/S/M) ≤ y ∧ y ≤ M*(J/S)/4 ∧ |S*(y-x)| ≤ 1 := by
  have sp : 0 < S := by linarith
  have mp : 0 < M := by linarith
  have bot : 1 ≤ J/M := (one_le_div mp).mpr mj
  have eq : 10^7*J/M=10^7*(J/M) := by ring
  have lj : 10^7 ≤ j := by linarith only [il,eq,bot]
  obtain ⟨a,b⟩ := abs_le.mp small
  have xp : 0 ≤ x := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ n*x) (by linarith)
  have yp : 0 ≤ y := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ n*y) (by linarith)
  have xl := mul_le_mul_of_nonneg_right hs xp
  have yl := mul_le_mul_of_nonneg_right ps yp
  have yu := mul_le_mul_of_nonneg_right hs yp
  refine ⟨xp,?_,?_,?_,?_⟩
  · rw [←mul_div_assoc,le_div_iff₀ sp]
    linarith only [xl,hi,ih,lj]
  · rw [show 4*(J/S/M)=(4*(J/M))/S by ring,div_le_iff₀ sp]
    linarith only [yl,lo,a,eq,il,bot]
  · rw [show M*(J/S)/4=M*J/4/S by ring,le_div_iff₀ sp]
    linarith only [yu,hi,ih,lj,b]
  rw [abs_mul,abs_of_pos sp]
  rw [abs_mul,abs_of_pos (by linarith : 0 < n)] at small
  linarith only [small,mul_le_mul_of_nonneg_right hs (abs_nonneg (y-x))]
