import AFTD.Prelude

/-!
# condorcet_oblivious_second_variation

Topic: social_choice   Node: 27e22e2df591

Provenance: helper lemma. IN-2930, OP-4157. The independent sampling argument in https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666 motivates this separate question on fixed recipes. See state/campaigns/condorcet_oblivious_sampling_ceiling/ordered.md for the conditional rank model and experiments 83483 and 83610. The claim concerns inequalities for rank distributions, without deterministic realization.

If 0<A<B, 0<b and 2b≤A+B, then for some real v,w one has (1−b/B)v² + 3(1−b/A)w² − (1−b/(3A+B))(v+3w)² > 0.
-/

open Finset
set_option maxHeartbeats 3200000

theorem condorcet_oblivious_second_variation
    (A B b : ℝ) (ha : 0 < A) (hab : A < B) (hb : 0 < b) (h : 2*b ≤ A+B) :
    ∃ v w : ℝ, 0 < (1-b/B)*v^2 + 3*(1-b/A)*w^2 -
      (1-b/(3*A+B))*(v+3*w)^2 := by
  have bp := ha.trans hab
  let c := 1-b/(3*A+B)
  let d := 1-b/B
  let e := 1-b/A
  have dc : d-c < 0 := by
    have lt : b/(3*A+B) < b/B := div_lt_div_of_pos_left hb bp (by linarith)
    unfold d c
    linarith
  have id : (d-c)*(e-3*c)-3*c^2 =
      -3*(3*A*B-2*A*b+B^2-2*B*b)/(B*(3*A+B)) := by
    unfold d c e
    have pp : 0 < 3*A+B := by positivity
    field_simp
    ring
  have neg : (d-c)*(e-3*c)-3*c^2 < 0 := by
    rw [id]
    have p : 0 < 3*A*B-2*A*b+B^2-2*B*b := by
      linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ A+B by positivity),
        mul_pos ha (sub_pos.mpr hab)]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  refine ⟨3*c,d-c,?_⟩
  change 0 < d*(3*c)^2 + 3*e*(d-c)^2 - c*(3*c+3*(d-c))^2
  linarith only [mul_pos_of_neg_of_neg dc neg]
