import AFTD.Prelude

/-!
# centered_unit_variance_positive_part_bound

Topic: online_algorithms   Node: b378ef65e041

Provenance: helper lemma. OP-3053, proposed here following arXiv:2612.01408 and arXiv:2406.15876. The general large-capacity limit with unknown t-wise activation law is not stated in those papers.

Every finite centered law of second moment one has expected positive part at most one half. The quadratic (z+1)²/4 majorizes the positive part.
-/

open Finset

theorem centered_unit_variance_positive_part_bound {V : Type*} [Fintype V]
    (w z : V → ℝ) (hw : ∀ i, 0≤ w i) (h₀ : (∑ i,w i)=1)
    (h₁ : (∑ i,w i*z i)=0) (h₂ : (∑ i,w i*(z i)^2)=1) :
    (∑ i,w i*max (z i) 0)≤ 1/2 := by
  have point (y : ℝ) : max y 0≤ (y+1)^2/4 := by
    apply max_le
    · nlinarith only [sq_nonneg (y-1)]
    · positivity
  have h := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (point (z i)) (hw i))
  have row (i : V) : w i*((z i+1)^2/4)=(w i*(z i)^2+2*(w i*z i)+w i)/4 := by ring
  simp only [row,← sum_div,sum_add_distrib,← mul_sum,h₀,h₁,h₂] at h
  linarith only [h]
