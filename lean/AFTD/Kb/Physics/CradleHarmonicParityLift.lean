import AFTD.Prelude
import AFTD.Kb.Physics.CradleResonanceCutoffBudget

/-!
# cradle_harmonic_parity_lift

Topic: classical_mechanics   Node: 1c9ff3bdd61d

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Take j=m+2 times the ceiling of (m(q+√2)−m)/2. Apply CradleCut.separation with M=|m|, d=m to both endpoints j−mq and j−2−mq.

For integers q and m with m nonzero there is an integer j of the parity of m such that j−m(q+√2) belongs to [1/(20|m|),2−1/(20|m|)].
-/

open Finset

theorem cradle_harmonic_parity_lift (q m : ℤ) (hm : m ≠ 0) :
    ∃ j : ℤ, Even (j-m) ∧
      let d := (j:ℝ)-(m:ℝ)*((q:ℝ)+Real.sqrt 2)
      1/(20*|(m:ℝ)|) ≤ d ∧ d ≤ 2-1/(20*|(m:ℝ)|) := by
  let x := ((m:ℝ)*((q:ℝ)+Real.sqrt 2)-m)/2
  let z := ⌈x⌉
  let j := m+2*z
  refine ⟨j,⟨z,by unfold j;ring⟩,?_⟩
  intro d
  have hx : x ≤ (z:ℝ) := Int.le_ceil _
  have hz : (z:ℝ) < x+1 := Int.ceil_lt_add_one _
  have ed : d = 2*((z:ℝ)-x) := by unfold d j x; push_cast;ring
  have hd : 0 ≤ d := by linarith
  have h2 : d ≤ 2 := by linarith
  have pm : 1 ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have h := CradleCut.separation pm hm (by linarith)
  have h0 := h (j-m*q)
  have h1 := h (j-2-m*q)
  rw [show (m:ℝ)*Real.sqrt 2-((j-m*q:ℤ):ℝ) = -d by unfold d; push_cast;ring,
    abs_neg,abs_of_nonneg hd] at h0
  rw [show (m:ℝ)*Real.sqrt 2-((j-2-m*q:ℤ):ℝ) = 2-d by unfold d; push_cast;ring,
    abs_of_nonneg (by linarith : 0 ≤ 2-d)] at h1
  exact ⟨h0.le,by linarith⟩
