import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionDeficit

/-!
# coloring_profile_projection_pooled_gap

Topic: information   Node: 6e5c7ebee1a8

Provenance: helper lemma. OP-4256, IN-3388. Toward coloring_profile_projection_adjacent and coloring_profile_nested_shared_optimum for unequal sizes, using the vertex deletion method of OP-3937. Related questions in arXiv:2612.27023 Theorem IV.13 and arXiv:2612.29650 Theorem 11. Certify the ordered triple with affine intermediate budgets of slopes 1/20 and 1/10. Check the two adjacent grid witnesses in every permutation to refute reduction to separate blocks of length at most two. Experiment 92330.

Set z=1/60, L=21/60, (s₀,s₁,s₂)=(24,29,33)/60. Write Bᵢ(x,A)=(1−sᵢ+x)(A+x)−x and Cᵢⱼₖ(a,b,c)=Bᵢ(a,Bⱼ(b,Bₖ(c,L))). For any nonnegative grid multiples a≤b≤c, C₀₁₂(a,b,c)≥0 with equality at (9z,9z,9z). Yet in every permutation ijk, Cᵢⱼₖ is negative at both (9z,9z,8z) and (9z,8z,8z).
-/

namespace ColoringPooled
open ColoringHigh

lemma separate {x : ℝ} (g : grid (1/60) x) :
    x ≤ 9/60 ∨ 10/60 ≤ x := by
  obtain ⟨n,rfl⟩ := g
  rcases le_or_gt n 9 with a|a
  · left
    have b : (n:ℝ) ≤ 9 := by exact_mod_cast a
    linarith
  right
  have b : (10:ℝ) ≤ n := by exact_mod_cast a
  linarith

lemma price {a b c : ℝ} (ga : grid (1/60) a) (gb : grid (1/60) b) (_cn : 0 ≤ c)
    (ab : a ≤ b) (bc : b ≤ c) :
    a ≤ (1-24/60+a)*((1-29/60+b)*((1-33/60+c)*(21/60+c)-c+b)-b+a) := by
  let f (x : ℝ) := 1/20+(x-9/60)/20
  let g (x : ℝ) := 3/20+(x-9/60)/10
  have one : a ≤ (1-24/60+a)*(f a+a) := by
    unfold f
    rcases separate ga with l|l
    · linarith only [l,sq_nonneg (a-9/60)]
    linarith only [mul_nonneg (show 0 ≤ a-9/60 by linarith) (show 0 ≤ a-10/60 by linarith),l]
  have two : f b+b ≤ (1-29/60+b)*(g b+b) := by
    unfold f g
    rcases separate gb with l|l
    · linarith only [l,sq_nonneg (b-9/60)]
    linarith only [mul_nonneg (show 0 ≤ b-9/60 by linarith) (show 0 ≤ b-10/60 by linarith),l]
  have three : g c+c ≤ (1-33/60+c)*(21/60+c) := by
    unfold g
    linarith only [sq_nonneg (c-9/60)]
  have zp : (0:ℝ) < 1/60 := by norm_num
  have f1 : f a ≤ f b := by unfold f; linarith only [ab]
  have g1 : g b ≤ g c := by unfold g; linarith only [bc]
  refine one.trans (mul_le_mul_of_nonneg_left ?_ (by linarith only [ga.nonneg zp]))
  have h : g b ≤ (1-33/60+c)*(21/60+c)-c := by linarith only [g1,three]
  linarith only [f1,two,mul_le_mul_of_nonneg_left h
    (show 0 ≤ 1-29/60+b by linarith only [gb.nonneg zp])]

end ColoringPooled

open ColoringHigh in
set_option maxHeartbeats 1200000 in
theorem coloring_profile_projection_pooled_gap :
    let z : ℝ := 1/60
    let s : Fin 3 → ℝ := ![24/60,29/60,33/60]
    let L : ℝ := 21/60
    let B := fun (i : Fin 3) (x A : ℝ) => (1-s i+x)*(A+x)-x
    let C := fun (i j k : Fin 3) (a b c : ℝ) => B i a (B j b (B k c L))
    (∀ a b c, grid z a → grid z b → grid z c → a ≤ b → b ≤ c → 0 ≤ C 0 1 2 a b c) ∧
    C 0 1 2 (9*z) (9*z) (9*z) = 0 ∧
    ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      C i j k (9*z) (9*z) (8*z) < 0 ∧ C i j k (9*z) (8*z) (8*z) < 0 := by
  intro z s L B C
  refine ⟨?_,?_,?_⟩
  · intro a b c ga gb gc ab bc
    exact sub_nonneg.mpr (ColoringPooled.price ga gb (gc.nonneg (by norm_num [z])) ab bc)
  · have a : s 0 = 24/60 := rfl
    have b : s 1 = 29/60 := rfl
    have c : s 2 = 33/60 := rfl
    norm_num [C,B,L,a,b,c,z]
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [C,B,L,s,z]
