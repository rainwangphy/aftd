import AFTD.Prelude

/-!
# rank_pair_six_rigidity

Topic: social_choice   Node: adac550884f4

Provenance: original. Related work: IN-3896. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2. Binary X-rays. Compare arXiv:2608.01442 §5, in particular Proposition 5.4, https://arxiv.org/pdf/2608.01442#page=15. Experiments 101060–101062, 101074, 101077. The full two-interval conjecture is not contradicted.

For real matrices W with rows 0 through 5 and columns labelled 0,1,2,3,6,7, take the conjunction of two assertions. First, for every W, having nonnegative entries, row and column sums one, antidiagonal sums one on 1,2,5,7,9,10 and zero entries off these antidiagonals (Rules W) is equivalent to W being the explicit matrix candidate with twelve halves and all other entries zero. Second, there is no real matrix W satisfying Rules W whose every entry equals 0 or 1.
-/

open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
namespace RankSix

abbrev Index := Fin 6
def label : Index → ℕ := ![0,1,2,3,6,7]
def total : Index → ℕ := ![1,2,5,7,9,10]
noncomputable def candidate : Index → Index → ℝ :=
  ![![0,1/2,1/2,0,0,0],
    ![1/2,1/2,0,0,0,0],
    ![0,0,0,1/2,0,1/2],
    ![0,0,0,0,1/2,1/2],
    ![0,0,0,1/2,1/2,0],
    ![1/2,0,1/2,0,0,0]]

def Rules (W : Index → Index → ℝ) :=
  (∀ i j, 0 ≤ W i j) ∧
  (∀ i, ∑ j, W i j = 1) ∧
  (∀ j, ∑ i, W i j = 1) ∧
  (∀ k, (∑ i : Index, ∑ j : Index,
    if i.val + label j = total k then W i j else 0) = 1) ∧
  ∀ i j : Index, (∀ k, i.val + label j ≠ total k) → W i j = 0

private lemma valid : Rules candidate := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [candidate]
  · intro i
    fin_cases i <;> simp [candidate,Fin.sum_univ_six] <;> norm_num
  · intro j
    fin_cases j <;> simp [candidate,Fin.sum_univ_six] <;> norm_num
  · intro k
    fin_cases k <;> simp [candidate,Fin.sum_univ_six,label,total] <;> norm_num
  · intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert e; decide)

private lemma unique (W : Index → Index → ℝ) (ok : Rules W) : W = candidate := by
  obtain ⟨nonneg,row,col,diag,off⟩ := ok
  have w00 := off 0 0 (by decide)
  have w03 := off 0 3 (by decide)
  have w04 := off 0 4 (by decide)
  have w12 := off 1 2 (by decide)
  have w13 := off 1 3 (by decide)
  have w15 := off 1 5 (by decide)
  have w21 := off 2 1 (by decide)
  have w22 := off 2 2 (by decide)
  have w24 := off 2 4 (by decide)
  have w30 := off 3 0 (by decide)
  have w31 := off 3 1 (by decide)
  have w33 := off 3 3 (by decide)
  have w40 := off 4 0 (by decide)
  have w42 := off 4 2 (by decide)
  have w45 := off 4 5 (by decide)
  have w51 := off 5 1 (by decide)
  have w53 := off 5 3 (by decide)
  have w54 := off 5 4 (by decide)
  have w55 := off 5 5 (by decide)
  have r0 := row 0
  have r1 := row 1
  have r2 := row 2
  have r3 := row 3
  have r4 := row 4
  have r5 := row 5
  have c0 := col 0
  have c1 := col 1
  have c2 := col 2
  have c3 := col 3
  have c4 := col 4
  have c5 := col 5
  have d0 := diag 0
  have d1 := diag 1
  have d2 := diag 2
  have d3 := diag 3
  have d4 := diag 4
  have d5 := diag 5
  simp only [Fin.sum_univ_six,w00,w03,w04,w12,w13,w15,w21,w22,w24,w30,w31,w33,w40,w42,w45,w51,w53,w54,w55,zero_add,add_zero] at r0 r1 r2 r3 r4 r5 c0 c1 c2 c3 c4 c5 d0 d1 d2 d3 d4 d5
  simp [label,total] at d0 d1 d2 d3 d4 d5
  have z : W 0 5 + W 1 4 = 0 := by
    linear_combination d0 + d1 + d2 + d3 - c0 - c1 - c2 - c3
  have z' : W 3 2 + W 4 1 = 0 := by
    linear_combination c0 + c1 + c2 - r5 - d0 - d1
  have w05 : W 0 5 = 0 := by linarith only [z,nonneg 0 5,nonneg 1 4]
  have w14 : W 1 4 = 0 := by linarith only [z,w05]
  have w32 : W 3 2 = 0 := by linarith only [z',nonneg 3 2,nonneg 4 1]
  have w41 : W 4 1 = 0 := by linarith only [z',w32]
  have w01 : W 0 1 = 1/2 := by linarith only [c1,r1,d0,w14,w41]
  have w10 : W 1 0 = 1/2 := by linarith only [d0,w01]
  have w11 : W 1 1 = 1/2 := by linarith only [r1,w10,w14]
  have w02 : W 0 2 = 1/2 := by linarith only [r0,w01,w05]
  have w20 : W 2 0 = 0 := by linarith only [d1,w02,w11]
  have w50 : W 5 0 = 1/2 := by linarith only [c0,w10,w20]
  have w52 : W 5 2 = 1/2 := by linarith only [r5,w50]
  have w23 : W 2 3 = 1/2 := by linarith only [d2,w32,w41,w50]
  have w25 : W 2 5 = 1/2 := by linarith only [r2,w20,w23]
  have w43 : W 4 3 = 1/2 := by linarith only [c3,w23]
  have w44 : W 4 4 = 1/2 := by linarith only [r4,w41,w43]
  have w34 : W 3 4 = 1/2 := by linarith only [d4,w25]
  have w35 : W 3 5 = 1/2 := by linarith only [r3,w32,w34]
  funext i j
  fin_cases i <;> fin_cases j <;> simp [candidate,w00,w01,w02,w03,w04,w05,w10,w11,w12,w13,w14,w15,w20,w21,w22,w23,w24,w25,w30,w31,w32,w33,w34,w35,w40,w41,w42,w43,w44,w45,w50,w51,w52,w53,w54,w55]

end RankSix
open RankSix

theorem rank_pair_six_rigidity :
    (∀ W : Index → Index → ℝ, Rules W ↔ W = candidate) ∧
    ¬∃ W : Index → Index → ℝ, Rules W ∧ (∀ i j, W i j = 0 ∨ W i j = 1) := by
  constructor
  · exact fun W => ⟨RankSix.unique W,fun e => e.symm ▸ RankSix.valid⟩
  rintro ⟨W,h,b⟩
  have t := b 0 1
  rw [RankSix.unique W h] at t
  norm_num [candidate] at t
